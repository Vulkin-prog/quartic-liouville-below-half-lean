# Reproduce the arithmetic proof

This is a separate Lean build. Run the following from the repository root
with the pinned Lean toolchain, Python 3.10 or newer, Git, symlink support
and the Mathlib cache. Use fresh work directories for a clean verification.

```sh
lake exe cache get
lake build
lake env python3 -B scripts/chowla/build.py --jobs 2
lake env python3 -B scripts/chowla/bridge.py
```

For the additional replay of the imported proof trees from an empty kernel,
pass `--fresh` to the last command. It can take hours. Provision several GB
beyond the normal Mathlib build and ample memory for replay. One worker
suffices for the compilation. The scripts do not change system settings.

The default scratch trees are `.lake/ordinary` and `.lake/grh`.
Both scripts accept `--work PATH --grh-work PATH` to relocate them.
Supply `--src DIR --grh-src DIR` to the first script if the pinned source
trees are already available locally. It checks the commits and the SHA-256
of every selected source both before and after the edits. It reconstructs
the dependency graph and verifies the timestamps of the generated objects.
Use `--prepare-only` on that script to stop before compilation. Altered files
are regenerated under the work directories. Upstream checkouts are read only
after the initial download.

The second script checks the manifests again and builds the four proof
modules from their `.lean.in` files. It makes a search path of symlinks that
retains the compiled declarations, including the private data, while omitting
optional interpreter code for the bulk of the proof-only imports. This
reduces the number of mapped files under Linux. It runs Lean with
`--trust=0`, checks axiom dependencies, runs `leanchecker --verbose Application`
and writes `.lake/ordinary/checked/report.json` on success. The optional
`--fresh` command replays `Unconditional` and its entire dependency tree.
[AuditAll.lean.in](AuditAll.lean.in) gives a shorter interactive axiom query.

[Recorded run](../../docs/chowla.json) · [Mathematical scope](../../docs/chowla.md)
· [Credits and upstream locations](NOTICE) · [Apache-2.0](../../LICENSE)

The paper's default Lake target and the Palomar comparison do not fetch
these two proof libraries or run this separate verification.
