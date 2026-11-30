import PEqualNP.Research.L_meta_8101.L_meta_8101_P8Finite
namespace Cached8101.CutNine.Certificate
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
def g480 : G := {(2,8),(3,4),(4,3),(5,7),(5,8),(6,1),(6,7),(7,5),(7,6),(8,0),(8,2)}
theorem n480 {P : G→Prop} (D : Theory P) : ¬P g480 :=
  lastNode D _ [0,1,2,3,5,6] [0,2] (by decide) (by decide) (by decide)
def g481 : G := {(1,8),(2,7),(3,2),(4,5),(5,4),(6,7),(6,8),(7,3),(7,6),(8,0),(8,1)}
theorem n481 {P : G→Prop} (D : Theory P) : ¬P g481 :=
  lastNode D _ [0,1,2,3,4,6] [0,1] (by decide) (by decide) (by decide)
def g482 : G := {(1,0),(2,8),(3,4),(4,3),(5,7),(6,7),(6,8),(7,5),(7,6),(8,2),(8,5)}
theorem n482 {P : G→Prop} (D : Theory P) : ¬P g482 :=
  lastNode D _ [0,1,2,3,5,6] [1,2] (by decide) (by decide) (by decide)
def g483 : G := {(2,8),(3,7),(4,1),(5,6),(5,8),(6,4),(6,5),(7,3),(7,4),(8,0),(8,2)}
theorem n483 {P : G→Prop} (D : Theory P) : ¬P g483 :=
  lastNode D _ [0,1,2,3,4,5] [0,2] (by decide) (by decide) (by decide)
def g484 : G := {(2,7),(3,6),(4,5),(5,4),(5,8),(6,3),(6,7),(7,1),(7,2),(8,0),(8,8)}
theorem n484 {P : G→Prop} (D : Theory P) : ¬P g484 :=
  lastNode D _ [0,1,2,3,4,8] [1,2] (by decide) (by decide) (by decide)
def g485 : G := {(1,8),(2,7),(3,6),(4,5),(5,0),(6,3),(6,8),(7,2),(7,5),(8,1),(8,4)}
theorem n485 {P : G→Prop} (D : Theory P) : ¬P g485 :=
  lastNode D _ [0,1,2,3,4,5] [1,2] (by decide) (by decide) (by decide)
def g486 : G := {(2,8),(3,7),(4,1),(5,4),(5,6),(6,4),(6,5),(7,3),(7,8),(8,0),(8,2)}
theorem n486 {P : G→Prop} (D : Theory P) : ¬P g486 :=
  lastNode D _ [0,1,2,3,4,5] [0,2] (by decide) (by decide) (by decide)
def g487 : G := {(1,0),(2,8),(3,7),(4,6),(5,8),(6,4),(6,7),(7,3),(7,5),(8,2),(8,5)}
theorem n487 {P : G→Prop} (D : Theory P) : ¬P g487 :=
  lastNode D _ [0,1,2,3,4,5] [1,2] (by decide) (by decide) (by decide)
def g488 : G := {(1,8),(2,7),(3,6),(4,5),(5,8),(6,3),(6,4),(7,0),(7,2),(8,1),(8,5)}
theorem n488 {P : G→Prop} (D : Theory P) : ¬P g488 :=
  lastNode D _ [0,1,2,3,4,5] [0,1] (by decide) (by decide) (by decide)
def g489 : G := {(0,8),(1,7),(2,6),(3,2),(4,5),(5,4),(6,8),(7,1),(7,3),(8,0),(8,6)}
theorem n489 {P : G→Prop} (D : Theory P) : ¬P g489 :=
  lastNode D _ [0,1,2,3,4,6] [0,1] (by decide) (by decide) (by decide)
def g490 : G := {(1,7),(2,6),(3,4),(4,3),(5,7),(6,0),(6,2),(7,1),(7,5),(8,5),(8,8)}
theorem n490 {P : G→Prop} (D : Theory P) : ¬P g490 :=
  lastNode D _ [0,1,2,3,5,8] [0,1] (by decide) (by decide) (by decide)
def g491 : G := {(1,8),(2,7),(3,4),(4,3),(5,7),(6,5),(6,8),(7,2),(7,5),(8,0),(8,1)}
theorem n491 {P : G→Prop} (D : Theory P) : ¬P g491 :=
  lastNode D _ [0,1,2,3,5,6] [0,1] (by decide) (by decide) (by decide)
def g492 : G := {(1,8),(2,7),(3,6),(4,5),(5,7),(6,3),(6,8),(7,2),(7,5),(8,1),(8,4)}
theorem n492 {P : G→Prop} (D : Theory P) : ¬P g492 :=
  lastNode D _ [0,1,2,3,4,5] [0,1] (by decide) (by decide) (by decide)
def g493 : G := {(0,8),(1,8),(2,7),(3,6),(4,5),(5,4),(6,7),(7,2),(7,6),(8,1),(8,3)}
theorem n493 {P : G→Prop} (D : Theory P) : ¬P g493 :=
  lastNode D _ [0,1,2,3,4,6] [0,1] (by decide) (by decide) (by decide)
def g494 : G := {(0,7),(1,6),(2,5),(3,4),(4,3),(5,7),(6,1),(6,2),(7,0),(7,5),(8,8)}
theorem n494 {P : G→Prop} (D : Theory P) : ¬P g494 :=
  lastNode D _ [0,1,2,3,5,8] [0,1] (by decide) (by decide) (by decide)
def g495 : G := {(0,5),(1,8),(2,7),(3,4),(4,3),(5,6),(6,7),(7,2),(7,6),(8,1),(8,8)}
theorem n495 {P : G→Prop} (D : Theory P) : ¬P g495 :=
  lastNode D _ [0,1,2,3,5,6] [0,1] (by decide) (by decide) (by decide)
def g496 : G := {(0,7),(1,8),(2,6),(3,4),(4,3),(5,8),(6,2),(7,5),(7,6),(8,1),(8,5)}
theorem n496 {P : G→Prop} (D : Theory P) : ¬P g496 :=
  lastNode D _ [0,1,2,3,5,7] [0,1] (by decide) (by decide) (by decide)
def g497 : G := {(0,7),(1,6),(2,3),(3,2),(4,5),(5,4),(6,7),(7,0),(7,6),(8,1),(8,8)}
theorem n497 {P : G→Prop} (D : Theory P) : ¬P g497 :=
  lastNode D _ [0,1,2,4,6,8] [0,2] (by decide) (by decide) (by decide)
def g498 : G := {(0,4),(1,8),(2,7),(3,6),(4,5),(5,8),(6,3),(7,2),(7,6),(8,1),(8,5)}
theorem n498 {P : G→Prop} (D : Theory P) : ¬P g498 :=
  lastNode D _ [0,1,2,3,4,5] [0,1] (by decide) (by decide) (by decide)
def g499 : G := {(0,8),(1,5),(2,6),(3,4),(4,3),(5,8),(6,2),(7,1),(7,6),(8,0),(8,5)}
theorem n499 {P : G→Prop} (D : Theory P) : ¬P g499 :=
  lastNode D _ [0,1,2,3,5,7] [0,2] (by decide) (by decide) (by decide)
def g500 : G := {(1,8),(2,6),(3,4),(4,3),(5,6),(6,2),(6,5),(7,5),(7,7),(8,1),(8,8)}
theorem n500 {P : G→Prop} (D : Theory P) : ¬P g500 :=
  lastNode D _ [0,1,2,3,5,7] [0,1] (by decide) (by decide) (by decide)
def g501 : G := {(0,6),(1,2),(2,1),(3,4),(4,3),(5,6),(6,0),(6,5),(7,7),(8,5),(8,8)}
theorem n501 {P : G→Prop} (D : Theory P) : ¬P g501 :=
  lastNode D _ [0,1,3,5,7,8] [0,1] (by decide) (by decide) (by decide)
def g502 : G := {(1,7),(2,6),(3,5),(4,7),(5,3),(6,2),(6,5),(7,1),(7,4),(8,4),(8,8)}
theorem n502 {P : G→Prop} (D : Theory P) : ¬P g502 :=
  lastNode D _ [0,1,2,3,4,8] [0,1] (by decide) (by decide) (by decide)
def g503 : G := {(0,6),(1,7),(2,6),(3,4),(4,3),(5,7),(6,2),(7,1),(7,5),(8,5),(8,8)}
theorem n503 {P : G→Prop} (D : Theory P) : ¬P g503 :=
  lastNode D _ [0,1,2,3,5,8] [0,1] (by decide) (by decide) (by decide)
def g504 : G := {(0,5),(1,8),(2,6),(3,4),(4,3),(5,6),(6,2),(6,5),(7,7),(8,1),(8,8)}
theorem n504 {P : G→Prop} (D : Theory P) : ¬P g504 :=
  lastNode D _ [0,1,2,3,5,7] [0,1] (by decide) (by decide) (by decide)
def g505 : G := {(0,5),(1,7),(2,6),(3,4),(4,3),(5,7),(6,2),(6,4),(7,1),(7,5),(8,8)}
theorem n505 {P : G→Prop} (D : Theory P) : ¬P g505 :=
  lastNode D _ [0,1,2,3,5,8] [0,1] (by decide) (by decide) (by decide)
def g506 : G := {(0,6),(1,7),(2,5),(3,4),(4,3),(5,2),(6,7),(7,1),(7,6),(8,5),(8,8)}
theorem n506 {P : G→Prop} (D : Theory P) : ¬P g506 :=
  lastNode D _ [0,1,2,3,6,8] [0,1] (by decide) (by decide) (by decide)
def g507 : G := {(0,7),(1,5),(2,3),(3,2),(4,7),(5,1),(6,4),(6,5),(7,0),(7,4),(8,8)}
theorem n507 {P : G→Prop} (D : Theory P) : ¬P g507 :=
  lastNode D _ [0,1,2,4,6,8] [0,1] (by decide) (by decide) (by decide)
def g508 : G := {(2,7),(3,4),(4,3),(5,6),(5,7),(6,4),(6,5),(7,1),(7,2),(8,0),(8,8)}
theorem n508 {P : G→Prop} (D : Theory P) : ¬P g508 :=
  lastNode D _ [0,1,2,3,5,8] [1,2] (by decide) (by decide) (by decide)
def g509 : G := {(2,7),(3,6),(4,5),(5,4),(5,6),(6,3),(6,7),(7,1),(7,2),(8,0),(8,8)}
theorem n509 {P : G→Prop} (D : Theory P) : ¬P g509 :=
  lastNode D _ [0,1,2,3,4,8] [1,2] (by decide) (by decide) (by decide)
def g510 : G := {(1,8),(2,6),(3,5),(4,5),(5,4),(6,2),(6,3),(7,0),(7,7),(8,1),(8,8)}
theorem n510 {P : G→Prop} (D : Theory P) : ¬P g510 :=
  lastNode D _ [0,1,2,3,4,7] [1,2] (by decide) (by decide) (by decide)
def g511 : G := {(1,7),(2,6),(3,6),(4,5),(5,4),(6,3),(6,7),(7,1),(7,2),(8,0),(8,8)}
theorem n511 {P : G→Prop} (D : Theory P) : ¬P g511 :=
  lastNode D _ [0,1,2,3,4,8] [1,2] (by decide) (by decide) (by decide)
def g512 : G := {(1,7),(2,6),(3,5),(4,5),(5,4),(6,2),(6,7),(7,1),(7,3),(8,0),(8,8)}
theorem n512 {P : G→Prop} (D : Theory P) : ¬P g512 :=
  lastNode D _ [0,1,2,3,4,8] [1,2] (by decide) (by decide) (by decide)
def g513 : G := {(1,7),(2,7),(3,6),(4,5),(5,4),(6,2),(6,3),(7,1),(7,5),(8,0),(8,8)}
theorem n513 {P : G→Prop} (D : Theory P) : ¬P g513 :=
  lastNode D _ [0,1,2,3,4,8] [1,2] (by decide) (by decide) (by decide)
def g514 : G := {(0,6),(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(7,2),(7,5),(8,1),(8,8)}
theorem n514 {P : G→Prop} (D : Theory P) : ¬P g514 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] (by decide) (by decide) (by decide)
def g515 : G := {(0,6),(1,7),(2,8),(3,6),(4,5),(5,4),(6,3),(7,1),(7,7),(8,2),(8,8)}
theorem n515 {P : G→Prop} (D : Theory P) : ¬P g515 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] (by decide) (by decide) (by decide)
def g516 : G := {(0,7),(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(7,2),(7,6),(8,1),(8,8)}
theorem n516 {P : G→Prop} (D : Theory P) : ¬P g516 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] (by decide) (by decide) (by decide)
def g517 : G := {(1,8),(2,5),(3,4),(4,3),(5,2),(6,5),(6,7),(7,0),(7,6),(8,1),(8,8)}
theorem n517 {P : G→Prop} (D : Theory P) : ¬P g517 :=
  lastNode D _ [0,1,2,3,6] [0,1,2] (by decide) (by decide) (by decide)
def g518 : G := {(1,8),(2,5),(3,4),(4,3),(5,2),(6,5),(6,7),(7,6),(7,7),(8,1),(8,8)}
theorem n518 {P : G→Prop} (D : Theory P) : ¬P g518 :=
  lastNode D _ [0,1,2,3,6] [0,1,2] (by decide) (by decide) (by decide)
def g519 : G := {(1,8),(2,7),(3,4),(4,3),(5,6),(6,5),(6,7),(7,2),(7,5),(8,1),(8,8)}
theorem n519 {P : G→Prop} (D : Theory P) : ¬P g519 :=
  lastNode D _ [0,1,2,3,5] [0,1,2] (by decide) (by decide) (by decide)
def g520 : G := {(0,8),(1,6),(2,5),(3,4),(4,3),(5,2),(6,1),(6,5),(7,7),(8,0),(8,8)}
theorem n520 {P : G→Prop} (D : Theory P) : ¬P g520 :=
  lastNode D _ [0,1,2,3,7] [0,1,2] (by decide) (by decide) (by decide)
def g521 : G := {(1,8),(2,7),(3,5),(4,6),(5,3),(6,4),(6,5),(7,2),(7,4),(8,1),(8,8)}
theorem n521 {P : G→Prop} (D : Theory P) : ¬P g521 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] (by decide) (by decide) (by decide)
def g522 : G := {(0,6),(1,8),(2,5),(3,4),(4,3),(5,2),(6,7),(7,5),(7,6),(8,1),(8,8)}
theorem n522 {P : G→Prop} (D : Theory P) : ¬P g522 :=
  lastNode D _ [0,1,2,3,6] [0,1,2] (by decide) (by decide) (by decide)
def g523 : G := {(1,7),(2,8),(3,6),(4,5),(5,4),(6,3),(6,5),(7,1),(7,7),(8,2),(8,8)}
theorem n523 {P : G→Prop} (D : Theory P) : ¬P g523 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] (by decide) (by decide) (by decide)
def g524 : G := {(1,6),(2,7),(3,8),(4,5),(5,4),(6,1),(6,6),(7,2),(7,7),(8,3),(8,8)}
theorem n524 {P : G→Prop} (D : Theory P) : ¬P g524 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] (by decide) (by decide) (by decide)
def g525 : G := {(0,7),(1,8),(2,3),(3,2),(4,5),(5,4),(6,6),(7,0),(7,7),(8,1),(8,8)}
theorem n525 {P : G→Prop} (D : Theory P) : ¬P g525 :=
  lastNode D _ [0,1,2,4,6] [0,1,2] (by decide) (by decide) (by decide)
def g526 : G := {(0,8),(1,6),(2,3),(3,2),(4,5),(5,4),(6,1),(7,6),(7,7),(8,0),(8,8)}
theorem n526 {P : G→Prop} (D : Theory P) : ¬P g526 :=
  lastNode D _ [0,1,2,4,7] [0,1,2] (by decide) (by decide) (by decide)
def g527 : G := {(2,4),(3,8),(4,2),(5,4),(5,6),(6,3),(6,5),(7,1),(7,7),(8,3),(8,8)}
theorem n527 {P : G→Prop} (D : Theory P) : ¬P g527 :=
  lastNode D _ [0,1,2,3,5,7] [0,2] (by decide) (by decide) (by decide)
end Cached8101.CutNine.Certificate
