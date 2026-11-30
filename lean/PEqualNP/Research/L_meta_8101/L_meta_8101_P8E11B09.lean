import PEqualNP.Research.L_meta_8101.L_meta_8101_P8EFinite
namespace Cached8101.CutEight.Certificate
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
def g432 : G := {(1,8),(2,5),(3,4),(4,3),(5,2),(6,5),(6,7),(7,1),(7,6),(8,0),(8,4)}
theorem n432 {P : G→Prop} (D : Theory P) : ¬P g432 :=
  lastNode D _ [0,1,2,3,6] [1,2,3] true false (by decide) (by decide) (by decide)
def g433 : G := {(1,6),(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(7,2),(7,7),(8,0),(8,5)}
theorem n433 {P : G→Prop} (D : Theory P) : ¬P g433 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g434 : G := {(0,8),(1,6),(2,7),(3,4),(4,3),(5,6),(6,5),(7,2),(7,7),(8,1),(8,5)}
theorem n434 {P : G→Prop} (D : Theory P) : ¬P g434 :=
  lastNode D _ [0,1,2,3,5] [0,2,3] true false (by decide) (by decide) (by decide)
def g435 : G := {(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(6,5),(7,2),(7,7),(8,0),(8,4)}
theorem n435 {P : G→Prop} (D : Theory P) : ¬P g435 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g436 : G := {(1,8),(2,7),(3,4),(4,3),(5,6),(6,1),(6,5),(7,2),(7,7),(8,0),(8,5)}
theorem n436 {P : G→Prop} (D : Theory P) : ¬P g436 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g437 : G := {(1,6),(1,8),(2,7),(3,4),(4,3),(5,6),(6,5),(7,2),(7,7),(8,0),(8,5)}
theorem n437 {P : G→Prop} (D : Theory P) : ¬P g437 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g438 : G := {(1,8),(2,6),(3,7),(4,5),(5,4),(6,2),(6,6),(7,3),(7,7),(8,0),(8,5)}
theorem n438 {P : G→Prop} (D : Theory P) : ¬P g438 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g439 : G := {(1,8),(2,7),(3,4),(4,3),(5,6),(6,5),(6,6),(7,2),(7,7),(8,0),(8,5)}
theorem n439 {P : G→Prop} (D : Theory P) : ¬P g439 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g440 : G := {(1,6),(1,8),(2,3),(3,2),(4,7),(5,6),(6,5),(7,4),(7,5),(8,0),(8,4)}
theorem n440 {P : G→Prop} (D : Theory P) : ¬P g440 :=
  lastNode D _ [0,1,2,4,5] [1,2,5] true false (by decide) (by decide) (by decide)
def g441 : G := {(1,6),(1,8),(2,3),(3,2),(4,5),(5,4),(6,7),(7,5),(7,6),(8,0),(8,4)}
theorem n441 {P : G→Prop} (D : Theory P) : ¬P g441 :=
  lastNode D _ [0,1,2,4,6] [0,1,2,4] true true (by decide) (by decide) (by decide)
def g442 : G := {(1,6),(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(7,2),(7,5),(8,0),(8,4)}
theorem n442 {P : G→Prop} (D : Theory P) : ¬P g442 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g443 : G := {(0,7),(1,6),(1,8),(2,6),(3,4),(4,3),(5,7),(6,2),(7,5),(8,0),(8,5)}
theorem n443 {P : G→Prop} (D : Theory P) : ¬P g443 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g444 : G := {(1,6),(1,8),(2,5),(3,4),(4,3),(5,2),(6,7),(7,6),(7,7),(8,0),(8,5)}
theorem n444 {P : G→Prop} (D : Theory P) : ¬P g444 :=
  lastNode D _ [0,1,2,3,6] [1,2,3] true false (by decide) (by decide) (by decide)
def g445 : G := {(1,6),(2,3),(3,2),(4,7),(5,6),(5,8),(6,1),(7,4),(7,5),(8,0),(8,4)}
theorem n445 {P : G→Prop} (D : Theory P) : ¬P g445 :=
  lastNode D _ [0,1,2,4,5] [1,2,5] true false (by decide) (by decide) (by decide)
def g446 : G := {(1,6),(1,8),(2,7),(3,4),(4,3),(5,6),(6,5),(7,2),(7,5),(8,0),(8,4)}
theorem n446 {P : G→Prop} (D : Theory P) : ¬P g446 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g447 : G := {(1,6),(1,8),(2,6),(3,4),(4,3),(5,7),(6,2),(7,5),(7,7),(8,0),(8,5)}
theorem n447 {P : G→Prop} (D : Theory P) : ¬P g447 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g448 : G := {(0,7),(1,6),(1,8),(2,5),(3,4),(4,3),(5,2),(6,7),(7,6),(8,0),(8,5)}
theorem n448 {P : G→Prop} (D : Theory P) : ¬P g448 :=
  lastNode D _ [0,1,2,3,6] [1,2,3] true false (by decide) (by decide) (by decide)
def g449 : G := {(1,4),(2,3),(3,2),(4,1),(5,6),(5,8),(6,7),(7,5),(7,6),(8,0),(8,4)}
theorem n449 {P : G→Prop} (D : Theory P) : ¬P g449 :=
  lastNode D _ [0,1,2,5,6] [1,2,5] true false (by decide) (by decide) (by decide)
def g450 : G := {(1,8),(2,6),(3,4),(4,3),(5,7),(6,2),(6,7),(7,1),(7,5),(8,0),(8,5)}
theorem n450 {P : G→Prop} (D : Theory P) : ¬P g450 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g451 : G := {(0,8),(1,7),(2,3),(3,2),(4,5),(5,4),(6,7),(7,0),(7,6),(8,1),(8,6)}
theorem n451 {P : G→Prop} (D : Theory P) : ¬P g451 :=
  lastNode D _ [0,1,2,4,6] [0,2,4] true false (by decide) (by decide) (by decide)
def g452 : G := {(0,6),(0,8),(1,7),(2,5),(3,6),(4,5),(5,4),(6,3),(7,1),(7,2),(8,0)}
theorem n452 {P : G→Prop} (D : Theory P) : ¬P g452 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g453 : G := {(0,8),(1,6),(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(7,0),(7,2),(8,1)}
theorem n453 {P : G→Prop} (D : Theory P) : ¬P g453 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g454 : G := {(1,6),(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(6,7),(7,0),(7,2),(8,1)}
theorem n454 {P : G→Prop} (D : Theory P) : ¬P g454 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g455 : G := {(1,5),(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(6,7),(7,0),(7,2),(8,1)}
theorem n455 {P : G→Prop} (D : Theory P) : ¬P g455 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g456 : G := {(1,6),(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(7,0),(7,2),(8,1),(8,7)}
theorem n456 {P : G→Prop} (D : Theory P) : ¬P g456 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g457 : G := {(1,5),(1,8),(2,7),(3,6),(4,5),(5,4),(6,0),(6,3),(7,2),(7,7),(8,1)}
theorem n457 {P : G→Prop} (D : Theory P) : ¬P g457 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g458 : G := {(1,7),(1,8),(2,7),(3,6),(4,5),(5,4),(6,0),(6,3),(7,2),(7,5),(8,1)}
theorem n458 {P : G→Prop} (D : Theory P) : ¬P g458 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g459 : G := {(1,6),(1,8),(2,7),(3,6),(4,5),(5,4),(5,8),(6,3),(7,0),(7,2),(8,1)}
theorem n459 {P : G→Prop} (D : Theory P) : ¬P g459 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g460 : G := {(1,6),(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(6,8),(7,0),(7,2),(8,1)}
theorem n460 {P : G→Prop} (D : Theory P) : ¬P g460 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g461 : G := {(0,8),(1,7),(1,8),(2,7),(3,4),(4,3),(5,6),(6,5),(7,0),(7,2),(8,1)}
theorem n461 {P : G→Prop} (D : Theory P) : ¬P g461 :=
  lastNode D _ [0,1,2,3,5] [0,2,3] true false (by decide) (by decide) (by decide)
def g462 : G := {(0,8),(1,6),(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(7,2),(7,5),(8,1)}
theorem n462 {P : G→Prop} (D : Theory P) : ¬P g462 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g463 : G := {(0,8),(1,6),(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(7,2),(7,7),(8,1)}
theorem n463 {P : G→Prop} (D : Theory P) : ¬P g463 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g464 : G := {(0,8),(1,7),(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(7,2),(8,1),(8,6)}
theorem n464 {P : G→Prop} (D : Theory P) : ¬P g464 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g465 : G := {(0,8),(1,7),(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(7,2),(7,6),(8,1)}
theorem n465 {P : G→Prop} (D : Theory P) : ¬P g465 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g466 : G := {(0,8),(1,7),(1,8),(2,7),(3,4),(4,3),(5,6),(6,5),(7,2),(8,0),(8,1)}
theorem n466 {P : G→Prop} (D : Theory P) : ¬P g466 :=
  lastNode D _ [0,1,2,3,5] [2,3,5] true false (by decide) (by decide) (by decide)
def g467 : G := {(0,7),(1,6),(1,8),(2,7),(3,6),(4,5),(5,4),(5,8),(6,3),(7,2),(8,1)}
theorem n467 {P : G→Prop} (D : Theory P) : ¬P g467 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g468 : G := {(0,7),(1,6),(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(7,2),(7,8),(8,1)}
theorem n468 {P : G→Prop} (D : Theory P) : ¬P g468 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g469 : G := {(1,6),(1,8),(2,5),(3,4),(4,3),(5,2),(5,8),(6,7),(7,0),(7,6),(8,1)}
theorem n469 {P : G→Prop} (D : Theory P) : ¬P g469 :=
  lastNode D _ [0,1,2,3,6] [0,2,3] true false (by decide) (by decide) (by decide)
def g470 : G := {(1,6),(1,8),(2,5),(3,4),(4,3),(4,8),(5,2),(6,7),(7,5),(7,6),(8,1)}
theorem n470 {P : G→Prop} (D : Theory P) : ¬P g470 :=
  lastNode D _ [0,1,2,3,6] [0,2,3] true false (by decide) (by decide) (by decide)
def g471 : G := {(0,6),(1,7),(2,5),(3,4),(4,3),(5,2),(5,8),(6,7),(6,8),(7,1),(8,6)}
theorem n471 {P : G→Prop} (D : Theory P) : ¬P g471 :=
  lastNode D _ [0,1,2,3,6] [0,1,2] true false (by decide) (by decide) (by decide)
def g472 : G := {(1,6),(1,8),(2,5),(3,4),(4,3),(5,2),(5,8),(6,7),(7,6),(7,7),(8,1)}
theorem n472 {P : G→Prop} (D : Theory P) : ¬P g472 :=
  lastNode D _ [0,1,2,3,6] [0,2,3] true false (by decide) (by decide) (by decide)
def g473 : G := {(0,6),(0,8),(1,6),(2,5),(3,4),(4,3),(5,2),(5,8),(6,1),(7,7),(8,0)}
theorem n473 {P : G→Prop} (D : Theory P) : ¬P g473 :=
  lastNode D _ [0,1,2,3,7] [1,2,3] true false (by decide) (by decide) (by decide)
def g474 : G := {(1,5),(1,8),(2,6),(3,4),(4,3),(5,7),(6,2),(6,8),(7,5),(7,6),(8,1)}
theorem n474 {P : G→Prop} (D : Theory P) : ¬P g474 :=
  lastNode D _ [0,1,2,3,5] [0,2,3] true false (by decide) (by decide) (by decide)
def g475 : G := {(0,7),(1,6),(1,8),(2,5),(3,4),(4,3),(5,2),(5,8),(6,7),(7,6),(8,1)}
theorem n475 {P : G→Prop} (D : Theory P) : ¬P g475 :=
  lastNode D _ [0,1,2,3,6] [0,2,3] true false (by decide) (by decide) (by decide)
def g476 : G := {(1,4),(2,3),(3,2),(4,1),(4,8),(5,6),(5,8),(6,7),(7,5),(7,6),(8,5)}
theorem n476 {P : G→Prop} (D : Theory P) : ¬P g476 :=
  lastNode D _ [0,1,2,5,6] [0,1,2] true false (by decide) (by decide) (by decide)
def g477 : G := {(1,7),(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(6,8),(7,0),(7,2),(8,1)}
theorem n477 {P : G→Prop} (D : Theory P) : ¬P g477 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g478 : G := {(1,7),(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(6,5),(7,0),(7,2),(8,1)}
theorem n478 {P : G→Prop} (D : Theory P) : ¬P g478 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g479 : G := {(0,7),(0,8),(1,7),(2,6),(3,6),(4,5),(5,4),(6,3),(7,1),(7,2),(8,0)}
theorem n479 {P : G→Prop} (D : Theory P) : ¬P g479 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
end Cached8101.CutEight.Certificate
