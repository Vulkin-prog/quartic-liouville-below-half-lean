#!/usr/bin/env python3
"""Check both external proof trees and the paper application in an ordinary Lean process."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
from build import HERE, ROOT, WORK, GRH, MATHLIB, PINS, OPTIONS
from build import capture, digest, check_objects, verify, path

JOIN = ['ZeroBridge', 'GRHBridge', 'Unconditional', 'Application']
ARITHMETIC = ['ZeroBridge.realize', 'Chowla.shift_chowla'] + [
    'UnconditionalChowla.' + n for n in
    ['shifts', 'patterns', 'affine', 'localCriterion', 'localUniformity']]


def link(base, target, f):
    dst = target / f.relative_to(base)
    if dst.is_symlink() or dst.exists():
        verify(dst.resolve() == f.resolve(), 'Inconsistent link '+str(dst))
        return
    dst.parent.mkdir(parents=True, exist_ok=True)
    dst.symlink_to(f.absolute())


def environment(work, grh):
    """Use every kernel data part. Avoid mapping optional interpreter code for proof files."""
    out = work/'checked'
    out.mkdir(parents=True, exist_ok=True)
    mathlib = ROOT/'.lake/packages/mathlib/.lake/build/lib/lean'
    for base, dest, prefix in [(work/'build', out/'proofs',''),
                               (mathlib, out/'lib', 'Mathlib')]:
        for suffix in ['.olean','.olean.server','.olean.private']:
            for p in base.rglob('*'+suffix):
                if p.relative_to(base).parts[0].startswith(prefix):
                    link(base,dest,p)
    for area in ['Tactic','Util','Lean']:
        for p in (mathlib/'Mathlib'/area).rglob('*.ir*'):
            if p.name.endswith(('.ir.sig','.ir')):
                link(mathlib,out/'lib',p)
    roots = [out/'lib',out/'proofs',grh/'build']
    os.environ['LEAN_PATH'] = os.pathsep.join(map(str,roots))+os.pathsep+os.environ.get('LEAN_PATH','')
    return out


def check_sources(work, grh):
    result = {}
    for which, folder in [('chowla',work), ('grh',grh)]:
        data = check_objects(folder,which)
        top,repo,pin = PINS[which]
        result[which] = dict(top=top,source=repo+'/tree/'+pin,
            modules=len(data),modified_files=sum('replace_lines' in row for row in data.values()),
            changes=sum(len(row.get('replace_lines',[])) for row in data.values()),
            manifest_sha256=digest((HERE/(which+'.json')).read_bytes()))
    return result


def compile_lean(out, name):
    text = (HERE/(name+'.lean.in')).read_bytes()
    (out/(name+'.lean')).write_bytes(text)
    subprocess.run(['lean','--trust=0',*OPTIONS,'-o',str(out/'proofs'/(name+'.olean')),
                    name+'.lean'],cwd=out,check=True)
    print('Checked',name,flush=True)
    return digest(text)


def axioms(out, top, names):
    content = 'import '+top+'\n'+''.join('#print axioms '+n+'\n' for n in names)
    (out/'PrintAxioms.lean').write_text(content,encoding='utf8')
    txt = capture('lean','--trust=0',*OPTIONS,'PrintAxioms.lean',cwd=out)
    results = {}
    for n in names:
        m = re.search(re.escape("'"+n+"' depends on axioms: ")+r'\[([^\]]+)\]',txt)
        if m:
            deps = sorted(x.strip() for x in m[1].split(','))
        else:
            verify("'"+n+"' does not depend on any axioms" in txt, 'Missing audit for '+n)
            deps = []
        verify(set(deps)<={'propext','Classical.choice','Quot.sound'}, 'Unexpected axiom for '+n)
        results[n] = deps
    return results


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--work',type=Path,default=WORK)
    cli.add_argument('--grh-work',type=Path,default=GRH)
    cli.add_argument('--fresh',action='store_true',
        help='Replay every declaration including both source developments from an empty kernel')
    args = cli.parse_args()
    work,grh = args.work.resolve(),args.grh_work.resolve()
    src = check_sources(work,grh)
    out = environment(work,grh)
    files = {name:compile_lean(out,name) for name in JOIN}
    code = (out/'Application.lean').read_text(encoding='utf8')
    names = ARITHMETIC+['WindowLaws.'+n for n in re.findall(r'^theorem (\w+)',code,re.M)]
    deps = axioms(out,'Application',names)
    print('Axioms checked for',len(deps),'results.',flush=True)
    cmds = [['leanchecker','--verbose','Application']]
    if args.fresh:
        cmds.append(['leanchecker','--fresh','--verbose','Unconditional'])
    for cmd in cmds:
        print('Running',' '.join(cmd),flush=True)
        subprocess.run(cmd,cwd=out,check=True)
    result = dict(lean='v4.37.0-rc2',mathlib=MATHLIB,ports=src,
                  source_sha256=files,axioms=deps,checks=cmds,status='accepted',
                  scope='External proof port and application. Separate from the Palomar comparison.')
    (out/'report.json').write_text(json.dumps(result,indent=2)+'\n')
    print('Verified. See checked/report.json',flush=True)


if __name__ == '__main__':
    main()
