# L-meta-8101 case ledger

## Parent and coordinates

[parent-statement.txt](L-meta-8101-parent-statement.txt) contains the exact cached statement, including binder order and the edge convention. Its SHA-256 is `711f8c0069648b52b464c7148be0cb5703068869d23477809e94ca7fa3d1cf20`. The source checkout is `open-goat/pequalnp-proofs` at `0c2830d2859ce3da93bbce25c7cfb7d39a8be2c7` with Lean 4.36.0 and its committed Mathlib manifest. Points and lines each have 21 indices. A point and a line are incident when line minus point modulo 21 belongs to {0,5,7,17,20}. The statement quantifies over two disjoint signed operand sets at each of 20 coordinates. It imposes per-vertex width at most four, pair width at most six for a nonincident cross-shore pair, representation of every minimal vertex cover, and separation of both ends of each edge.

The theorem `ExactP27TenBeyondSixteen.fromArchive` gives an equivalence between that statement and the absence of a triple `(K,f,S)` satisfying its defined `Residual K f S`. Use that exact residual as the base predicate for this ledger. It retains the earlier restrictions on actual candidates. Its `assignment` theorem supplies ownership, preferred singletons and the tight-set witness needed by the signed-row theorems. No implication from an arbitrary numerical row back to a signed candidate is asserted. [Parent equivalence and assignment](../../lean/PEqualNP/Research/L_meta_8101/L_meta_8101_ExactP27TenBeyondSixteen.lean) · [Candidate](../../lean/PEqualNP/Research/L_meta_8101/L_meta_8101_OfflineCheckpoint.lean) · [Tight set](../../lean/PEqualNP/Research/L_meta_8101/L_meta_8101_TightOwnerSet.lean)

For either shore `c`, write `C(c) = SixCore.core K.A K.B c`. It consists of vertices of that shore for which neither sign of any coordinate is the singleton containing that vertex. Write `a=|C(c)|`, `b=|C(!c)|`, and `E=edges C(c) C(!c)`. Each incidence is counted once. The owner map `f` assigns each vertex a signed operand on which it is the unique member of its shore. It uses a singleton when available. The shared count `k=(paired f).card` counts signed operands used by owners on both shores. The pure counts `p,q` count nonempty unused signed operands entirely on each respective shore. [Core](../../lean/PEqualNP/Research/L_meta_8101/L_meta_8101_OfflineCheckpoint.lean) · [Pure signs](../../lean/PEqualNP/Research/L_meta_8101/L_meta_8101_TagBackupDestinations.lean) · [Crossings](../../lean/PEqualNP/Research/L_meta_8101/L_meta_8101_P7CrossMoments.lean)

A directed signed row is `(k,p,q,t,D) = actualRow K f c`. The triple `t=countTypes K f c` classifies mixed unused signs by the two tagged-holder counts. Its first class includes all signs with zero holders opposite, including zero on both shores. Its second class requires zero on the selected shore and positive opposite. Its third requires positive counts on both. The four entries of `D`, in order, are tagged–tagged, fringe–tagged, tagged–fringe and fringe–fringe incidences. Tagged vertices use a shared owner, and fringe vertices are the rest of the core. Swapping shores sends `D=(z,x,y,w)` to `(z,y,x,w)`. The checked filter tests for an opposite row with that incidence tuple. It does not require the mixed type to transpose. [Row definition](../../lean/PEqualNP/Research/L_meta_8101/L_meta_8101_P21ApplyPrice.lean) · [Mixed types](../../lean/PEqualNP/Research/L_meta_8101/L_meta_8101_P15MixedType.lean) · [Incidence swap](../../lean/PEqualNP/Research/L_meta_8101/L_meta_8101_P11ValidRows.lean)

## Disjoint crossing cases

Apply the global predicates first. Both cores have size at least nine, and `k≥6`. The ordered size/sign bounds are recorded in `nineFloorCounts` and `nineFloorTotal` (1,204 ordered triples). The sorted size projection contains 80 pairs: for small shore 9 the larger shore is 9–15, for 10 it is 10–18, for 11 it is 11–19, and for 12–21 it is between that small size and 21. These are numerical filters. Every applicable row of the checked geometry bound `Density.lower` also requires `Density.atSize(a,b).floor ≤ E`. [Shared floor](../../lean/PEqualNP/Research/L_meta_8101/L_meta_8101_Cloud8101SixOrMore.lean) · [Core and triple bounds](../../lean/PEqualNP/Research/L_meta_8101/L_meta_8101_Cloud8101BothCoresNine.lean) · [Size projection](../../lean/PEqualNP/Research/L_meta_8101/L_meta_8101_ExactP27TenBeyondSixteen.lean) · [Geometry grid](../../lean/PEqualNP/Research/L_meta_8101/L_meta_8101_P11PlaneGrid.lean)

| Mutually exclusive crossing region | Excluded cases and necessary remainder |
| --- | --- |
| `E≤15` | All normalized candidates are excluded. The floor comes from `ExactP18SixteenFloor.Residual` and its proved parent equivalence. |
| `E=16` | Both cores must be 10. All 9×9, 9×10 and 9×11 signed families are excluded at this crossing count in both orientations. Other sizes fail the checked shape condition. At 10×10, the two necessary signed families are `(k,p,q)=(6,2,2)` and `(7,2,2)`. Actual directed rows must belong to `P28VerifiedSquare.both6` or `both7`, respectively, for each shore. Those lists have 26 and 50 entries. |
| `E=17` | For `a≤b`, only (9,9), (9,10), (9,11), (9,12), (10,10), (10,11) survive the size condition. Apply the shared/pure and fringe restrictions below. At 9×9 the two conditional floors of 18 remove the matching signed cases. A general signed classification of these six size families is unfinished. |
| `E≥18` | The base normalized-candidate predicate, size/sign windows, per-size incidence floors and the crossing-independent restrictions below still apply. The exact-16 row lists apply only at 16. Higher-crossing signed families have no complete exclusion in this handoff. |

[Global crossing floor](../../lean/PEqualNP/Research/L_meta_8101/L_meta_8101_ExactP18SixteenFloor.lean) · [Sixteen and seventeen size cases](../../lean/PEqualNP/Research/L_meta_8101/L_meta_8101_ExactP27TenBeyondSixteen.lean) · [Exact-16 signed residual](../../lean/PEqualNP/Research/L_meta_8101/L_meta_8101_P28VerifiedSquare.lean)

## Exact-16 allocations

Pure counts in this table are ordered by selecting the shore with fewer pure signs first. Each complete family exclusion holds for either physical orientation under that convention.

| Shared count | Verified exclusion at 10×10/16 | Remaining directed numerical rows |
| --- | --- | --- |
| 6 | Pure counts (1,1), (1,2), (1,3). For (2,2), the coverage theorem gives 47 rows. Direct certificates exclude 18. Three more have no permitted opposite incidence tuple. | 26 with (2,2). |
| 7 | Pure counts (2,3) are excluded in either orientation. For (2,2), the coverage theorem gives 68 rows. Direct certificates exclude 17. One more has no permitted opposite incidence tuple. | 50 with (2,2). |
| 8 | (2,2), (2,3), (3,3) are all excluded. The 17 and 14 certificates for (2,2) and (3,3) close those families together with their physical coverage theorems. | 0. |
| 9 | The only possible (3,3) family is excluded. | 0. |
| 10 | The only possible (4,4) family is excluded. | 0. |

The initial square inventory rules out other shared and pure counts at 16. The 9×10 closure uses the checked six- and seven-shared integrations together with the earlier sign-count and coverage lemmas. Final endpoints subsume their earlier, weaker count windows. The full 9×11 and 9×9 closures are inherited independently of this square row enumeration. [Initial square inventory](../../lean/PEqualNP/Research/L_meta_8101/L_meta_8101_P21FamiliesFinalCompanion.lean) · [Six-shared 9×10](../../lean/PEqualNP/Research/L_meta_8101/L_meta_8101_P27SixTen.lean) · [Seven-shared 9×10](../../lean/PEqualNP/Research/L_meta_8101/L_meta_8101_P27SevenTenClosed.lean) · [9×11](../../lean/PEqualNP/Research/L_meta_8101/L_meta_8101_ExactP23ElevenBeyondSixteen.lean) · [9×9](../../lean/PEqualNP/Research/L_meta_8101/L_meta_8101_ExactP20SquareFloor.lean)

[exact-16-rows.csv](L-meta-8101-exact-16-rows.csv) identifies every row of the 47- and 68-row catalogues and all 31 frozen eight-shared certificate rows. It maps each directly excluded row to its actual file and declaration. Rows excluded by the opposite-shore test cite the combined theorem. `countBoth6`, `countBoth7` count the lists, and `bothOrientations6`, `bothOrientations7` prove their necessity for actual assignments. Counts alone do not discharge a family. [Combined theorem](../../lean/PEqualNP/Research/L_meta_8101/L_meta_8101_P28VerifiedSquare.lean) · [Direct exclusions](../../lean/PEqualNP/Research/L_meta_8101/L_meta_8101_P28ExistingRowExclusions.lean) · [Six-shared coverage](../../lean/PEqualNP/Research/L_meta_8101/L_meta_8101_P28KnownRowsK6.lean) · [Seven-shared coverage](../../lean/PEqualNP/Research/L_meta_8101/L_meta_8101_P28KnownRowsK7.lean)

## Restrictions carried into 17 and higher crossings

These predicates quantify over either shore. The pure counts refer to that orientation.

| Exact predicate | Checked consequence | Declaration |
| --- | --- | --- |
| `(a,b,k,p,q)=(10,10,10,4,4)` | Excluded at every crossing count. | `ExactP27TenBeyondSixteen.anyCrossing` |
| `(a,b,k,p,q)=(9,9,9,3,4)` | Excluded, including the swapped orientation. | `ExactP27TenBeyondSixteen.anyCrossing` |
| `(a,b,k,p,q)=(11,11,11,4,5)` | Excluded, including the swapped orientation. | `ExactP27TenBeyondSixteen.largerSquare` |
| `a=b=k=9` and `mixed K f c=∅` | `E≥18`. | `Cached8101.Cross.nineFullEnergy` |
| `(a,b,k,p,q)=(9,9,6,2,2)` and `D.w=0` | `D.x≥7`, `D.y≥7`, `D.z≥4`, `E≥18`. | `Cached8101.Cross.BlockBudget.Fringe18.separatedEighteen` |

The exact accumulated predicates and proof terms are preserved in the sources. The table highlights the separately checked restrictions that affect interpretation of the 17-plus frontier. [Crossing-independent exclusions](../../lean/PEqualNP/Research/L_meta_8101/L_meta_8101_ExactP27TenBeyondSixteen.lean) · [No mixed sign](../../lean/PEqualNP/Research/L_meta_8101/L_meta_8101_P8FullEnergy.lean) · [No fringe–fringe incidence](../../lean/PEqualNP/Research/L_meta_8101/L_meta_8101_P18SeparatedCost.lean)

## Verification status

The original source builds and independent kernel replays have separate receipts. The two final checkpoints listed in the README were independently replayed. The raw integer inputs in the evidence directory explain the certificate data; their mathematical use goes through the checked Lean row exclusions. The residual rows are unfinished and carry no counterexample or feasibility claim. No new searches, proof synthesis or desk checker run were used to prepare this ledger. A superseded, uncompiled local assembly sketch is excluded from the evidence. The official one-file format and runner budget are outside this research PR.

## What it would take to close seven shared signs

At 10×10/16 the (2,3) family is closed for either shore order. The (2,2) denominator is 68 directed allocations. Of the 50 still open after the certified incidence swap, 46 have mixed type 001, two have type 010 and two have type 100. The CSV gives their exact allocation IDs and prior search outcomes. Closing this family requires a proof excluding every actual assignment in those rows. A single lemma could cover several rows. Seventeen have budget-limited entries totaling 148.381 seconds in the frozen search ledger; 33 have no entry there. Those figures do not estimate the time needed for a successful proof. Seven-shared candidates above 16 require separate work. [All 50 allocation IDs and search evidence](L-meta-8101-seven-shared-open.csv) · [Exclusion for (2,3)](../../lean/PEqualNP/Research/L_meta_8101/L_meta_8101_P27SquareCutK7P2Q3.lean)
