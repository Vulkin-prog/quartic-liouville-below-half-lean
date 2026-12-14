#!/usr/bin/env python3
"""Validate a complete source replay and extract a portable summary."""
from hashlib import sha256
import json
from pathlib import Path
import re
import sys


def digest(p):
    with Path(p).open('rb') as f:
        h = sha256()
        for block in iter(lambda: f.read(2**20), b''):
            h.update(block)
    return h.hexdigest()


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def main(file):
    d = json.loads(Path(file).read_text())
    src, run = (Path(d[k]) for k in ('package_root', 'run_directory'))
    require(d['status'] == 'passed' and not d['dry_run'], 'execution failed')
    require(d['level'] == 'full' and d['selection_is_full'], 'incomplete selection')
    require(d['source_certificate_tree_unchanged'], 'source tree changed')
    stages = d['selected_stages']
    require(len(set(stages)) == len(stages) == 21 and
            stages == [s['name'] for s in d['stage_results'] if s['status'] == 'passed'],
            'incomplete stages')
    require(len(d['commands']) == 74 and len(d['checks']) == 40, 'unexpected suite')
    require(d['environment']['python_assertions'], 'disabled Python assertions')
    aux = d['auxiliary_programs_sha256']
    for k, h in aux.items():
        require(digest(src/k) == h, k)
    checks = []
    for c in d['checks']:
        require(c['status'] == 'passed', c['stage'])
        p, q = Path(c['produced']), Path(c['expected'])
        require(digest(p) == digest(q) == c['sha256'], q)
        require(p.stat().st_size == q.stat().st_size == c['bytes'], q)
        checks.append(dict(stage=c['stage'], produced=str(p.relative_to(run)),
                           expected=str(q.relative_to(src)), sha256=c['sha256'], bytes=c['bytes']))
    commands = []
    for c in d['commands']:
        require(c['status'] == 'passed' and c['returncode'] == 0, c['label'])
        item = {k:c[k] for k in ('stage', 'label', 'returncode')}
        for k in ('stdout', 'stderr'):
            data = Path(c[k]).read_bytes()
            require(sha256(data).hexdigest() == c[k+'_sha256'], c[k])
            if k == 'stdout' and c['label'] == 'five_main_ceilings':
                data = b'\n'.join(sorted(data.splitlines())) + b'\n'
            if k == 'stdout' and c['label'] == '40_exact_checks':
                data = re.sub(rb'in [0-9.]+ seconds', b'in <time> seconds', data)
                data = data.replace(str(run).encode(), b'<run>')
            item[k+'_sha256'] = sha256(data).hexdigest()
        commands.append(item)
    out = dict(source='https://doi.org/10.5281/zenodo.24443184',
               method='Run reproduce_all.py at level full with two jobs and Python bytecode output disabled.',
               environment={k:d['environment'][k] for k in ('platform','python','python_assertions','g++')},
               status='passed', source_certificate_tree_unchanged=True,
               stage_count=len(stages), command_count=len(commands), comparison_count=len(checks),
               normalisation='All 40 file comparisons are byte for byte. For command stdout only, sort the lines of five_main_ceilings and replace time and run directory in 40_exact_checks after checking the original hashes.',
               auxiliary_programs_sha256=aux, commands=commands, checks=checks)
    print(json.dumps(out, ensure_ascii=False, indent=2))


if __name__ == '__main__':
    main(sys.argv[1])
