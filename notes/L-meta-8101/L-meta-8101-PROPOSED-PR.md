# Checked L-meta-8101 exclusions and remaining signed assignments

## 1. Cases carved out

For the exact 20-coordinate signed-cover statement on the 42-vertex incidence graph, the checked normalization gives each vertex a preferred owner. Every remaining normalized candidate has **at least six shared signed operands, at least nine vertices in each core, and at least 16 crossing incidences**. These bounds hold with either shore listed first.

At 16 crossings the only possible core sizes are **10×10**. In particular, 9×9, 9×10 and 9×11 require at least 17 crossings across all sign counts. At 10×10/16, entire families with eight, nine or ten shared signs have been excluded. The only surviving pure-sign counts are two per shore. Row certificates and the checked opposite-shore condition further reduce the six- and seven-shared families.

## 2. Cases remaining

| Crossings | Necessary conditions after the checked exclusions |
| --- | --- |
| 16 | 10×10, two pure backup signs on each shore. Six shared signs leave **26** directed rows. Seven leave **50**. Each row specifies the mixed-sign counts and all four incidence counts. Every row is listed in [the exact ledger](L-meta-8101-exact-16-rows.csv). |
| 17 | Up to swapping shores, the possible sizes are **9×9, 9×10, 9×11, 9×12, 10×10 or 10×11**. The signed restrictions in the case ledger still apply. |
| 18 and above | The global size and sign filters, the accumulated normalized-candidate predicate and the crossing-independent exclusions still apply. The general signed case remains open. |

The counts of 26 and 50 are counts of directed numerical rows. Their realizability by signed operand assignments remains unknown. The parent conjecture remains unproved. [Exact predicates, symmetry and theorem map](L-meta-8101-CASES.md)

## 3. Exact proofs already computed

The package includes the verbatim parent statement, the checked Lean sources and their local dependencies, the certificate inputs, and the independent-replay receipts. Start with [ExactP27TenBeyondSixteen.lean](../../lean/PEqualNP/Research/L_meta_8101/L_meta_8101_ExactP27TenBeyondSixteen.lean) for the reduction from the parent to normalized candidates and the crossing floors. [P28VerifiedSquare.lean](../../lean/PEqualNP/Research/L_meta_8101/L_meta_8101_P28VerifiedSquare.lean) gives the final exact-16 counts and the row filters in both orientations. [Replay instructions](L-meta-8101-README.md)