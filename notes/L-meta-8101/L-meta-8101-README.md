# Private L-meta-8101 proof handoff

Open [the proposed title and PR body](L-meta-8101-PROPOSED-PR.md), then [the case ledger](L-meta-8101-CASES.md). The exact parent is in [parent-statement.txt](L-meta-8101-parent-statement.txt). This package is an unapplied research PR proposal. No GitHub PR or desk submission exists.

## Contents

- `lean/PEqualNP/Research/L_meta_8101/` contains 3,699 prefixed Lean source modules (754,991,469 bytes). Reversing only their local import names recovers all 754,686,591 original source bytes exactly. They include the finite certificate data and the proofs that apply them to assignments. [module-index.json](L-meta-8101-module-index.json) records each module’s SHA-256, size and imports. The sole external module import across these proof sources is `PEqualNP.Defs`.
- [exact-16-rows.csv](L-meta-8101-exact-16-rows.csv) maps the 115 six- and seven-shared catalogue rows and all 31 frozen eight-shared rows to an outcome and theorem. [seven-shared-open.csv](L-meta-8101-seven-shared-open.csv) lists the 50 surviving seven-shared allocation IDs and the available search evidence for each. [square-families.csv](L-meta-8101-square-families.csv) maps each whole-family exclusion to source.
- [size-floors.csv](L-meta-8101-size-floors.csv) gives the signed-size projection and the checked incidence floors for both orientations, transcribed from the finite table. The projection and the floors are necessary filters.
- `evidence/` contains the historical source builds, independent kernel replay receipts, axiom output and exact numeric inputs for the frozen rows. The Lean sources carry the proof data, so reading a solver result is unnecessary to check a row. [P27 standalone kernel run](evidence/p27/L-meta-8101-standalone-exact.log) · [P28 independent kernel run](evidence/p28/L-meta-8101-P28VerifiedSquare-replay.log) · [P28 axiom output](evidence/p28/L-meta-8101-P28VerifiedSquare.log)

## What ran

| Checkpoint | Original pinned Lean build | Separate kernel check | Verified conclusion |
| --- | ---: | ---: | --- |
| `ExactP27TenBeyondSixteen` | 241.924 s | 292.461 s for 39 declarations. A further standalone `leanchecker` run took 278.843 s with peak RSS 14,127,584 KiB. | The 9×10/16 closure is integrated. At 16 only 10×10 remains. It also records the exact-17 size list and crossing-independent restrictions. |
| `P28VerifiedSquare` | 10.517 s | 12.536 s for 31 declarations, peak RSS 14,091,620 KiB | At 10×10/16 the surviving families have pure counts (2,2). The six- and seven-shared directed row lists have lengths 26 and 50 after the checked opposite-shore condition. |

In the frozen P28 verification, 95 modules compiled in 4,501.028 cumulative seconds, then independent replay checked 10,694 logical declarations in 3,799.137 cumulative seconds across the recorded batches. The input and receipt IDs are separate for compilation and replay. The endpoint axiom audits report only `propext`, `Classical.choice` and `Quot.sound`, or a subset. The proof terms and source hashes are preserved. A new cold rebuild was not performed to make this package.

The latest 10×10 certificate inventory contains no compiled-only exclusions in the reported frontier. All 31 eight-shared row certificates and both family coverage bridges, the previously staged whole-family proofs, and the 18 + 17 stored row certificates for the surviving pure-count families passed independent replay. Different earlier branches reused some compiler-generated helpers. The P27 auxiliary recheck receipt records the one skipped compiler-only `SparseEnergy.bestWith._unsafe_rec` helper and the 435 logical declarations that passed. The standalone P27 root run and the P28 final audit are recorded separately. Historical scratch failures and uncompiled assembly ideas establish no cases. The remaining rows, higher-crossing classifications, original parent proof and formal desk submission are unfinished.

## Verify or replay

From this notes directory run `python3 L-meta-8101-replay.py verify --all` to check the prefixed sources, original body correspondence, imports and parent hash. [Repository layout and build commands](L-meta-8101-integration.md) covers targeted or full builds and independent kernel replay. Historic receipts describe their original module names and hashes. The mapping and current manifest identify the corresponding review files.

## Historical scope

Three previously merged reductions, #24218, #38401 and #38680, are distinct from this material. #38401 assumes `hConcrete20`; #38680 assumes `hNoWeightedCover`. The exact official script claim made earlier in this project returned “not free to you now (not open)”. No lease, accepted proof or confirmed points followed. Current reduction availability is unverified.
