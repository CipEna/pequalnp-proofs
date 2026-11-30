# Integrating the L-meta-8101 research handoff

This change adds a review of partial results to the existing `open-goat/pequalnp-proofs` history. The parent conjecture remains open. At 16 crossings, the checked frontier has 26 six-shared and 50 seven-shared directed rows at 10×10. [Exact case predicates](L-meta-8101-CASES.md) · [Directed rows](L-meta-8101-exact-16-rows.csv) · [Edited PR text](L-meta-8101-PROPOSED-PR.md)

## Project layout and provenance

The proof sources live under `lean/PEqualNP/Research/L_meta_8101/`, isolating them from the official Outside submission directory. A mathematical module formerly called `M` is now `PEqualNP.Research.L_meta_8101.L_meta_8101_M`. Local imports use those qualified module names. `PEqualNP.Defs` retains its original import. No declaration or proof body changed. The parent is preserved byte for byte. The rename was checked in both directions against the historical source manifest. [Current and archived source hashes](L-meta-8101-module-index.json) · [Parent statement](L-meta-8101-parent-statement.txt)

Each handoff filename starts with `L-meta-8101-` and each Lean filename starts with `L_meta_8101_`. The [file map](L-meta-8101-file-map.json) pairs each archived path with its repository path and archived SHA-256. Markdown links, the two case-to-source tables, stored batch order files and the executable replay manifest use the new layout. Historical receipts keep the module names and hashes they actually verified. The mathematical namespace names in the receipts therefore still identify the declarations in the sources.

The historical checkout was `0c2830d2859ce3da93bbce25c7cfb7d39a8be2c7`. The original archive SHA-256 was `1c27b46d034d26f8551c6718bffb7c4c9ff8b72bd45cd5465f2d77794dba6af3`. The latest edited PR body was used, with its relative link destinations adjusted for this layout. The only redaction from historical evidence is the host's `free_bytes` field in the P28 state receipt. The ZIP, Git metadata, credentials, machine configuration, dependency caches and compiled objects are excluded.

## Desk conventions

The project’s CONTRIBUTING rules require a desk proof to add one named Outside file that checks the exact parent theorem. The recorded join instructions require a reduction to prove the exact parent from two to four independent smaller library propositions. This review contains thousands of mutually dependent source modules, includes non-Outside imports and carries partial exclusions. It does not provide a completed parent theorem or an official reduction. 556 mathematical sources exceed the project's 512 KiB desk limit. A normal Git check-in can preserve those sources and is independent of desk eligibility. [Project rules](../../CONTRIBUTING.md)

## Rebuild and independent replay

Use an existing offline checkout with built `PEqualNP.Defs`, the pinned Mathlib cache and Lean 4.36.0 and its Lake on PATH. The script verifies the protected project inputs by their Git object IDs before any Lean build. The initial current-upstream validation snapshot `326f37dfaec48d7f9e0c26453e4b090d71e582ea` had the same definitions, manifest, toolchain and checker as the historical pin. Run these commands from `notes/L-meta-8101/`. The build directory must be empty. It is outside the tracked tree and must support symbolic links to the checkout's pinned Defs artifacts.

```sh
python3 L-meta-8101-replay.py verify --all
python3 L-meta-8101-replay.py build --checkout /path/to/prebuilt-project --objects /path/to/empty-objects
python3 L-meta-8101-replay.py replay --checkout /path/to/prebuilt-project --objects /path/to/empty-objects
```

The default roots are `ExactP27TenBeyondSixteen`, `P28VerifiedSquare`, `P8FullEnergy` and `P18SeparatedCost`. Use repeated `--module NAME` arguments to build or check selected roots. Use `--all` to include every archived module. Full builds of these dependencies require substantial time and disk. The scripts never take a lease, publish a result or contact the desk.

## Integration checks

A clean prefixed build compiled the complete six-module dependency closure for `P8PartialBalance`, `P7OrderClass` and `P7FourDiagram`. The pinned independent kernel checker replayed all three entry points. The sources compile against the original project definitions and retain the standard-axiom reports where printed.

A second clean prefixed build compiled the full dependency chain for `OfflineCheckpoint` and `TagBackupDestinations` in 235.205 seconds. Separate pinned kernel replay of both modules took 71.791 seconds. The axiom reports for `Cached8101.noFourDisjoint`, `Cached8101.allTagBackups` and `Cached8101.threeTagCapacity` list only `propext`, `Classical.choice` and `Quot.sound`. The standalone replay utility `L_meta_8101_P8MultiReplay.lean` also compiled under the pinned compiler.

A separate compatibility test compiled three exact renamed endpoint source files. For this test only, each directly imported renamed dependency was represented by a temporary module containing one ordinary import of its already-built historical counterpart. The new endpoint and its proof bodies were elaborated and independently kernel-replayed. The full renamed dependency trees were not rebuilt in this test.

| Exact renamed source | Build time | Independent endpoint replay |
| --- | ---: | ---: |
| `P28VerifiedSquare` | 11.186 s | 15.985 s |
| `P8FullEnergy` | 6.433 s | 9.646 s |
| `P18SeparatedCost` | 6.854 s | 12.269 s |

The earlier receipts for `ExactP27TenBeyondSixteen` include a standalone kernel replay. A new complete replay of the renamed 3,538-module closure has not been performed. Even a replay over its historical object names would require restoring 168 staged objects totaling 2,739 MiB, exceeding the available space during integration. No new case exclusion or production-checker acceptance is asserted.
