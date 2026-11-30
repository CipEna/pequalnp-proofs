import PEqualNP.Research.L_meta_8101.L_meta_8101_P8EFinite
namespace Cached8101.CutEight.Certificate
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
def g384 : G := {(1,8),(2,7),(3,4),(4,3),(5,6),(6,5),(6,7),(7,1),(7,2),(8,0),(8,5)}
theorem n384 {P : G→Prop} (D : Theory P) : ¬P g384 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g385 : G := {(1,8),(2,7),(3,5),(4,6),(5,3),(6,4),(6,7),(7,2),(7,5),(8,0),(8,4)}
theorem n385 {P : G→Prop} (D : Theory P) : ¬P g385 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g386 : G := {(1,8),(2,5),(3,4),(4,3),(5,2),(6,5),(6,7),(7,1),(7,6),(8,0),(8,7)}
theorem n386 {P : G→Prop} (D : Theory P) : ¬P g386 :=
  lastNode D _ [0,1,2,3,6] [1,2,3] true false (by decide) (by decide) (by decide)
def g387 : G := {(0,8),(1,0),(2,6),(3,4),(4,3),(5,7),(6,2),(7,5),(7,6),(8,1),(8,5)}
theorem n387 {P : G→Prop} (D : Theory P) : ¬P g387 :=
  lastNode D _ [0,1,2,3,5] [1,2,3,5] true true (by decide) (by decide) (by decide)
def g388 : G := {(1,5),(2,3),(3,2),(4,6),(5,1),(6,4),(6,5),(7,7),(7,8),(8,0),(8,4)}
theorem n388 {P : G→Prop} (D : Theory P) : ¬P g388 :=
  lastNode D _ [0,1,2,4,7] [0,1,2,4] true true (by decide) (by decide) (by decide)
def g389 : G := {(0,8),(1,6),(2,6),(3,5),(4,7),(5,3),(6,2),(7,4),(7,5),(8,1),(8,4)}
theorem n389 {P : G→Prop} (D : Theory P) : ¬P g389 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g390 : G := {(1,8),(2,5),(3,4),(4,3),(5,2),(6,5),(6,7),(7,4),(7,6),(8,0),(8,7)}
theorem n390 {P : G→Prop} (D : Theory P) : ¬P g390 :=
  lastNode D _ [0,1,2,3,6] [1,2,3] true false (by decide) (by decide) (by decide)
def g391 : G := {(1,8),(2,7),(3,5),(4,6),(5,3),(6,4),(6,5),(7,1),(7,2),(8,0),(8,4)}
theorem n391 {P : G→Prop} (D : Theory P) : ¬P g391 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g392 : G := {(1,6),(1,8),(2,6),(3,5),(4,7),(5,3),(6,2),(7,4),(7,5),(8,0),(8,4)}
theorem n392 {P : G→Prop} (D : Theory P) : ¬P g392 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g393 : G := {(1,8),(2,7),(3,5),(4,6),(5,3),(6,4),(6,5),(7,2),(7,7),(8,0),(8,4)}
theorem n393 {P : G→Prop} (D : Theory P) : ¬P g393 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g394 : G := {(0,8),(1,6),(2,7),(3,6),(4,5),(5,4),(6,3),(7,0),(7,2),(8,1),(8,5)}
theorem n394 {P : G→Prop} (D : Theory P) : ¬P g394 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g395 : G := {(1,7),(2,6),(3,4),(4,3),(5,6),(5,8),(6,2),(7,1),(7,5),(8,0),(8,4)}
theorem n395 {P : G→Prop} (D : Theory P) : ¬P g395 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g396 : G := {(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(6,5),(7,1),(7,2),(8,0),(8,4)}
theorem n396 {P : G→Prop} (D : Theory P) : ¬P g396 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g397 : G := {(0,8),(1,6),(2,7),(3,4),(4,3),(5,6),(6,5),(7,0),(7,2),(8,1),(8,5)}
theorem n397 {P : G→Prop} (D : Theory P) : ¬P g397 :=
  lastNode D _ [0,1,2,3,5] [0,2,3] true false (by decide) (by decide) (by decide)
def g398 : G := {(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(6,7),(7,1),(7,2),(8,0),(8,5)}
theorem n398 {P : G→Prop} (D : Theory P) : ¬P g398 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g399 : G := {(0,8),(1,7),(2,7),(3,6),(4,5),(5,4),(6,3),(7,0),(7,2),(8,1),(8,6)}
theorem n399 {P : G→Prop} (D : Theory P) : ¬P g399 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g400 : G := {(1,7),(2,3),(3,2),(4,6),(5,6),(5,8),(6,4),(7,1),(7,5),(8,0),(8,4)}
theorem n400 {P : G→Prop} (D : Theory P) : ¬P g400 :=
  lastNode D _ [0,1,2,4,5] [1,2,5] true false (by decide) (by decide) (by decide)
def g401 : G := {(1,8),(2,7),(3,6),(4,5),(5,4),(6,1),(6,3),(7,2),(7,7),(8,0),(8,5)}
theorem n401 {P : G→Prop} (D : Theory P) : ¬P g401 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g402 : G := {(1,8),(2,6),(3,4),(4,3),(5,7),(6,1),(6,2),(7,5),(7,7),(8,0),(8,5)}
theorem n402 {P : G→Prop} (D : Theory P) : ¬P g402 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g403 : G := {(0,8),(1,7),(2,5),(3,4),(4,3),(5,2),(6,0),(7,1),(7,6),(8,5),(8,6)}
theorem n403 {P : G→Prop} (D : Theory P) : ¬P g403 :=
  lastNode D _ [0,1,2,3,6] [1,2,3] true false (by decide) (by decide) (by decide)
def g404 : G := {(0,6),(1,2),(2,1),(3,4),(4,3),(5,7),(6,0),(7,5),(7,8),(8,5),(8,6)}
theorem n404 {P : G→Prop} (D : Theory P) : ¬P g404 :=
  lastNode D _ [0,1,3,5] [0,1,3] false false (by decide) (by decide) (by decide)
def g405 : G := {(0,8),(1,6),(2,3),(3,2),(4,5),(5,4),(6,1),(7,0),(7,7),(8,6),(8,7)}
theorem n405 {P : G→Prop} (D : Theory P) : ¬P g405 :=
  lastNode D _ [0,1,2,4,7] [1,2,4] true false (by decide) (by decide) (by decide)
def g406 : G := {(0,6),(1,7),(2,5),(3,4),(4,3),(5,2),(6,7),(6,8),(7,1),(8,0),(8,5)}
theorem n406 {P : G→Prop} (D : Theory P) : ¬P g406 :=
  lastNode D _ [0,1,2,3,6] [1,2,3] true false (by decide) (by decide) (by decide)
def g407 : G := {(0,8),(1,0),(2,7),(3,6),(4,5),(5,4),(6,3),(7,2),(7,6),(8,1),(8,5)}
theorem n407 {P : G→Prop} (D : Theory P) : ¬P g407 :=
  lastNode D _ [0,1,2,3,4] [2,3,4] true false (by decide) (by decide) (by decide)
def g408 : G := {(0,8),(1,0),(2,7),(3,6),(4,5),(5,4),(6,3),(7,2),(7,7),(8,1),(8,6)}
theorem n408 {P : G→Prop} (D : Theory P) : ¬P g408 :=
  lastNode D _ [0,1,2,3,4] [2,3,4] true false (by decide) (by decide) (by decide)
def g409 : G := {(0,8),(1,6),(2,5),(3,4),(4,3),(5,2),(6,1),(7,0),(7,6),(8,5),(8,7)}
theorem n409 {P : G→Prop} (D : Theory P) : ¬P g409 :=
  lastNode D _ [0,1,2,3,7] [1,2,3] true false (by decide) (by decide) (by decide)
def g410 : G := {(0,8),(1,7),(2,3),(3,2),(4,5),(5,4),(6,0),(7,1),(7,6),(8,6),(8,7)}
theorem n410 {P : G→Prop} (D : Theory P) : ¬P g410 :=
  lastNode D _ [0,1,2,4,6] [1,2,4] true false (by decide) (by decide) (by decide)
def g411 : G := {(0,8),(1,0),(2,7),(3,6),(4,5),(5,4),(6,3),(7,2),(7,6),(8,1),(8,7)}
theorem n411 {P : G→Prop} (D : Theory P) : ¬P g411 :=
  lastNode D _ [0,1,2,3,4] [2,3,4] true false (by decide) (by decide) (by decide)
def g412 : G := {(0,6),(1,6),(2,5),(3,4),(4,3),(5,2),(6,1),(7,7),(7,8),(8,0),(8,5)}
theorem n412 {P : G→Prop} (D : Theory P) : ¬P g412 :=
  lastNode D _ [0,1,2,3,7] [1,2,3] true false (by decide) (by decide) (by decide)
def g413 : G := {(1,6),(2,3),(3,2),(4,5),(5,4),(6,1),(6,5),(7,7),(7,8),(8,0),(8,4)}
theorem n413 {P : G→Prop} (D : Theory P) : ¬P g413 :=
  lastNode D _ [0,1,2,4,7] [0,1,2,4] true true (by decide) (by decide) (by decide)
def g414 : G := {(1,6),(2,5),(3,4),(4,3),(5,2),(6,1),(6,5),(7,7),(7,8),(8,0),(8,4)}
theorem n414 {P : G→Prop} (D : Theory P) : ¬P g414 :=
  lastNode D _ [0,1,2,3,7] [1,2,3] true false (by decide) (by decide) (by decide)
def g415 : G := {(0,6),(1,2),(2,1),(3,4),(4,3),(5,6),(6,5),(7,7),(7,8),(8,0),(8,5)}
theorem n415 {P : G→Prop} (D : Theory P) : ¬P g415 :=
  lastNode D _ [0,1,3,5,7] [0,1,3,5] true true (by decide) (by decide) (by decide)
def g416 : G := {(1,2),(2,1),(3,4),(4,3),(5,7),(6,6),(6,8),(7,5),(7,7),(8,0),(8,5)}
theorem n416 {P : G→Prop} (D : Theory P) : ¬P g416 :=
  lastNode D _ [0,1,3,5,6] [0,1,3,5] true true (by decide) (by decide) (by decide)
def g417 : G := {(1,7),(2,5),(3,4),(4,3),(5,2),(6,6),(6,8),(7,1),(7,7),(8,0),(8,5)}
theorem n417 {P : G→Prop} (D : Theory P) : ¬P g417 :=
  lastNode D _ [0,1,2,3,6] [1,2,3] true false (by decide) (by decide) (by decide)
def g418 : G := {(0,7),(1,6),(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(7,2),(8,0),(8,5)}
theorem n418 {P : G→Prop} (D : Theory P) : ¬P g418 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g419 : G := {(0,8),(1,6),(2,6),(3,4),(4,3),(5,7),(6,2),(7,0),(7,5),(8,1),(8,5)}
theorem n419 {P : G→Prop} (D : Theory P) : ¬P g419 :=
  lastNode D _ [0,1,2,3,5] [0,2,3] true false (by decide) (by decide) (by decide)
def g420 : G := {(0,8),(1,7),(2,7),(3,6),(4,5),(5,4),(6,3),(7,2),(7,6),(8,1),(8,5)}
theorem n420 {P : G→Prop} (D : Theory P) : ¬P g420 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g421 : G := {(0,8),(1,6),(2,7),(3,6),(4,5),(5,4),(6,3),(7,2),(7,5),(8,1),(8,4)}
theorem n421 {P : G→Prop} (D : Theory P) : ¬P g421 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g422 : G := {(0,7),(1,6),(1,8),(2,7),(3,4),(4,3),(5,6),(6,5),(7,2),(8,0),(8,5)}
theorem n422 {P : G→Prop} (D : Theory P) : ¬P g422 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g423 : G := {(0,8),(1,6),(2,7),(3,6),(4,5),(5,4),(6,3),(7,2),(7,7),(8,1),(8,5)}
theorem n423 {P : G→Prop} (D : Theory P) : ¬P g423 :=
  lastNode D _ [0,1,2,3,4] [0,2,3] true false (by decide) (by decide) (by decide)
def g424 : G := {(0,8),(1,7),(2,7),(3,4),(4,3),(5,6),(6,5),(7,2),(7,6),(8,1),(8,5)}
theorem n424 {P : G→Prop} (D : Theory P) : ¬P g424 :=
  lastNode D _ [0,1,2,3,5] [0,2,3] true false (by decide) (by decide) (by decide)
def g425 : G := {(0,8),(1,6),(2,6),(3,4),(4,3),(5,7),(6,2),(7,5),(7,7),(8,1),(8,5)}
theorem n425 {P : G→Prop} (D : Theory P) : ¬P g425 :=
  lastNode D _ [0,1,2,3,5] [0,2,3] true false (by decide) (by decide) (by decide)
def g426 : G := {(1,8),(2,6),(3,5),(4,7),(5,3),(6,2),(6,5),(7,1),(7,4),(8,0),(8,4)}
theorem n426 {P : G→Prop} (D : Theory P) : ¬P g426 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g427 : G := {(1,8),(2,5),(3,4),(4,3),(5,2),(6,5),(6,7),(7,6),(7,7),(8,0),(8,4)}
theorem n427 {P : G→Prop} (D : Theory P) : ¬P g427 :=
  lastNode D _ [0,1,2,3,6] [1,2,3] true false (by decide) (by decide) (by decide)
def g428 : G := {(1,8),(2,7),(3,4),(4,3),(5,6),(6,5),(6,7),(7,2),(7,5),(8,0),(8,4)}
theorem n428 {P : G→Prop} (D : Theory P) : ¬P g428 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g429 : G := {(1,8),(2,5),(3,7),(4,6),(5,2),(6,4),(6,5),(7,3),(7,4),(8,0),(8,3)}
theorem n429 {P : G→Prop} (D : Theory P) : ¬P g429 :=
  lastNode D _ [0,1,2,3,4] [1,2,4] true false (by decide) (by decide) (by decide)
def g430 : G := {(1,6),(1,8),(2,5),(3,4),(4,3),(5,2),(6,7),(7,5),(7,6),(8,0),(8,4)}
theorem n430 {P : G→Prop} (D : Theory P) : ¬P g430 :=
  lastNode D _ [0,1,2,3,6] [1,2,3] true false (by decide) (by decide) (by decide)
def g431 : G := {(0,8),(1,6),(2,5),(3,4),(4,3),(5,2),(6,7),(7,5),(7,6),(8,1),(8,4)}
theorem n431 {P : G→Prop} (D : Theory P) : ¬P g431 :=
  lastNode D _ [0,1,2,3,6] [0,2,3] true false (by decide) (by decide) (by decide)
end Cached8101.CutEight.Certificate
