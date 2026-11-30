import PEqualNP.Research.L_meta_8101.L_meta_8101_P8EFinite
namespace Cached8101.CutEight.Certificate
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
def g336 : G := {(0,8),(1,7),(2,6),(3,6),(4,5),(5,4),(6,3),(7,1),(7,2),(8,4),(8,5)}
theorem n336 {P : G→Prop} (D : Theory P) : ¬P g336 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] true false (by decide) (by decide) (by decide)
def g337 : G := {(1,6),(2,3),(3,2),(4,5),(5,4),(6,0),(6,1),(7,7),(7,8),(8,4),(8,5)}
theorem n337 {P : G→Prop} (D : Theory P) : ¬P g337 :=
  lastNode D _ [0,1,2,4,7] [0,1,2] true false (by decide) (by decide) (by decide)
def g338 : G := {(0,8),(2,7),(3,6),(4,5),(5,4),(6,1),(6,3),(7,2),(7,7),(8,4),(8,5)}
theorem n338 {P : G→Prop} (D : Theory P) : ¬P g338 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] true false (by decide) (by decide) (by decide)
def g339 : G := {(0,8),(1,7),(2,3),(3,2),(4,0),(5,6),(6,5),(7,1),(7,4),(8,5),(8,6)}
theorem n339 {P : G→Prop} (D : Theory P) : ¬P g339 :=
  lastNode D _ [0,1,2,4,5] [1,2,4] true false (by decide) (by decide) (by decide)
def g340 : G := {(0,6),(1,7),(2,3),(3,2),(4,5),(5,4),(6,7),(6,8),(7,1),(8,4),(8,5)}
theorem n340 {P : G→Prop} (D : Theory P) : ¬P g340 :=
  lastNode D _ [0,1,2,4,6] [0,1,2] true false (by decide) (by decide) (by decide)
def g341 : G := {(0,8),(1,6),(2,3),(3,2),(4,5),(5,4),(6,1),(7,0),(7,6),(8,4),(8,5)}
theorem n341 {P : G→Prop} (D : Theory P) : ¬P g341 :=
  lastNode D _ [0,1,2,4,7] [1,2,7] true false (by decide) (by decide) (by decide)
def g342 : G := {(0,8),(1,2),(2,1),(3,4),(4,3),(5,0),(6,7),(7,5),(7,6),(8,6),(8,7)}
theorem n342 {P : G→Prop} (D : Theory P) : ¬P g342 :=
  lastNode D _ [0,1,3,5,6] [1,3,5] true false (by decide) (by decide) (by decide)
def g343 : G := {(0,8),(1,0),(2,7),(3,6),(4,5),(5,4),(6,3),(7,2),(7,6),(8,4),(8,5)}
theorem n343 {P : G→Prop} (D : Theory P) : ¬P g343 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g344 : G := {(0,7),(1,2),(2,1),(3,4),(4,3),(5,6),(6,5),(7,0),(7,8),(8,5),(8,6)}
theorem n344 {P : G→Prop} (D : Theory P) : ¬P g344 :=
  lastNode D _ [0,1,3,5] [0,1,3] false false (by decide) (by decide) (by decide)
def g345 : G := {(0,8),(1,2),(2,1),(3,4),(4,3),(5,6),(6,5),(7,0),(7,7),(8,5),(8,6)}
theorem n345 {P : G→Prop} (D : Theory P) : ¬P g345 :=
  lastNode D _ [0,1,3,5] [0,1,3,7] true false (by decide) (by decide) (by decide)
def g346 : G := {(0,8),(1,0),(2,7),(3,4),(4,3),(5,6),(6,5),(7,2),(7,7),(8,5),(8,6)}
theorem n346 {P : G→Prop} (D : Theory P) : ¬P g346 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g347 : G := {(0,8),(1,0),(2,6),(3,4),(4,3),(5,7),(6,2),(7,5),(7,6),(8,5),(8,7)}
theorem n347 {P : G→Prop} (D : Theory P) : ¬P g347 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g348 : G := {(1,5),(2,3),(3,2),(4,6),(5,1),(6,4),(6,5),(7,7),(7,8),(8,4),(8,6)}
theorem n348 {P : G→Prop} (D : Theory P) : ¬P g348 :=
  lastNode D _ [0,1,2,4,7] [0,1,2] true false (by decide) (by decide) (by decide)
def g349 : G := {(0,6),(1,6),(2,3),(3,2),(4,5),(5,4),(6,1),(7,7),(7,8),(8,4),(8,5)}
theorem n349 {P : G→Prop} (D : Theory P) : ¬P g349 :=
  lastNode D _ [0,1,2,4,7] [0,1,2] true false (by decide) (by decide) (by decide)
def g350 : G := {(1,7),(2,3),(3,2),(4,5),(5,4),(6,6),(6,8),(7,1),(7,7),(8,4),(8,5)}
theorem n350 {P : G→Prop} (D : Theory P) : ¬P g350 :=
  lastNode D _ [0,1,2,4,6] [0,1,2] true false (by decide) (by decide) (by decide)
def g351 : G := {(1,6),(2,5),(3,4),(4,3),(5,2),(6,1),(6,5),(7,7),(7,8),(8,3),(8,4)}
theorem n351 {P : G→Prop} (D : Theory P) : ¬P g351 :=
  lastNode D _ [0,1,2,3,7] [0,1,2] true false (by decide) (by decide) (by decide)
def g352 : G := {(0,1),(1,0),(2,3),(3,2),(4,5),(5,4),(6,6),(7,7),(7,8),(8,4),(8,5)}
theorem n352 {P : G→Prop} (D : Theory P) : ¬P g352 :=
  lastNode D _ [0,2,4,6] [0,2,7] false false (by decide) (by decide) (by decide)
def g353 : G := {(1,2),(2,1),(3,4),(4,3),(5,6),(6,0),(6,5),(7,7),(7,8),(8,5),(8,6)}
theorem n353 {P : G→Prop} (D : Theory P) : ¬P g353 :=
  lastNode D _ [0,1,3,5,7] [0,1,3] true false (by decide) (by decide) (by decide)
def g354 : G := {(0,8),(1,6),(2,7),(3,6),(4,5),(5,4),(6,3),(7,2),(7,7),(8,4),(8,5)}
theorem n354 {P : G→Prop} (D : Theory P) : ¬P g354 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] true false (by decide) (by decide) (by decide)
def g355 : G := {(1,8),(2,7),(3,5),(4,6),(5,3),(6,4),(6,5),(7,2),(7,7),(8,4),(8,6)}
theorem n355 {P : G→Prop} (D : Theory P) : ¬P g355 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] true false (by decide) (by decide) (by decide)
def g356 : G := {(1,6),(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(7,2),(7,7),(8,4),(8,5)}
theorem n356 {P : G→Prop} (D : Theory P) : ¬P g356 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] true false (by decide) (by decide) (by decide)
def g357 : G := {(0,8),(1,7),(2,3),(3,2),(4,5),(5,4),(6,6),(7,1),(7,7),(8,4),(8,5)}
theorem n357 {P : G→Prop} (D : Theory P) : ¬P g357 :=
  lastNode D _ [0,1,2,4,6] [0,1,2] true false (by decide) (by decide) (by decide)
def g358 : G := {(0,8),(2,7),(3,4),(4,3),(5,6),(6,1),(6,5),(7,2),(7,7),(8,5),(8,6)}
theorem n358 {P : G→Prop} (D : Theory P) : ¬P g358 :=
  lastNode D _ [0,1,2,3,5] [0,1,2] true false (by decide) (by decide) (by decide)
def g359 : G := {(1,8),(2,6),(3,7),(4,5),(5,4),(6,2),(6,6),(7,3),(7,7),(8,4),(8,5)}
theorem n359 {P : G→Prop} (D : Theory P) : ¬P g359 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] true false (by decide) (by decide) (by decide)
def g360 : G := {(1,0),(1,8),(2,7),(3,4),(4,3),(5,6),(6,5),(7,2),(7,7),(8,5),(8,6)}
theorem n360 {P : G→Prop} (D : Theory P) : ¬P g360 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g361 : G := {(1,8),(2,5),(3,4),(4,3),(5,2),(6,5),(6,7),(7,1),(7,6),(8,6),(8,7)}
theorem n361 {P : G→Prop} (D : Theory P) : ¬P g361 :=
  lastNode D _ [0,1,2,3,6] [0,1,2] true false (by decide) (by decide) (by decide)
def g362 : G := {(0,8),(2,5),(3,4),(4,3),(5,2),(6,5),(6,7),(7,1),(7,6),(8,6),(8,7)}
theorem n362 {P : G→Prop} (D : Theory P) : ¬P g362 :=
  lastNode D _ [0,1,2,3,6] [0,1,2] true false (by decide) (by decide) (by decide)
def g363 : G := {(0,8),(1,5),(2,3),(3,2),(4,6),(5,1),(6,4),(6,5),(7,7),(8,4),(8,6)}
theorem n363 {P : G→Prop} (D : Theory P) : ¬P g363 :=
  lastNode D _ [0,1,2,4,7] [0,1,2] true false (by decide) (by decide) (by decide)
def g364 : G := {(1,0),(1,8),(2,6),(3,4),(4,3),(5,7),(6,2),(7,5),(7,6),(8,5),(8,7)}
theorem n364 {P : G→Prop} (D : Theory P) : ¬P g364 :=
  lastNode D _ [0,1,2,3,5] [1,2,3] true false (by decide) (by decide) (by decide)
def g365 : G := {(0,6),(0,8),(1,6),(2,3),(3,2),(4,5),(5,4),(6,1),(7,7),(8,4),(8,5)}
theorem n365 {P : G→Prop} (D : Theory P) : ¬P g365 :=
  lastNode D _ [0,1,2,4,7] [0,1,2] true false (by decide) (by decide) (by decide)
def g366 : G := {(0,8),(1,6),(2,3),(3,2),(4,5),(5,4),(6,1),(7,6),(7,7),(8,4),(8,5)}
theorem n366 {P : G→Prop} (D : Theory P) : ¬P g366 :=
  lastNode D _ [0,1,2,4,7] [0,1,2] true false (by decide) (by decide) (by decide)
def g367 : G := {(0,8),(1,6),(2,5),(3,4),(4,3),(5,2),(6,1),(6,5),(7,7),(8,3),(8,4)}
theorem n367 {P : G→Prop} (D : Theory P) : ¬P g367 :=
  lastNode D _ [0,1,2,3,7] [0,1,2] true false (by decide) (by decide) (by decide)
def g368 : G := {(0,8),(2,5),(3,4),(4,3),(5,2),(6,5),(6,7),(7,1),(7,6),(8,3),(8,4)}
theorem n368 {P : G→Prop} (D : Theory P) : ¬P g368 :=
  lastNode D _ [0,1,2,3,6] [0,1,2] true false (by decide) (by decide) (by decide)
def g369 : G := {(0,8),(2,6),(3,5),(4,7),(5,3),(6,2),(6,5),(7,1),(7,4),(8,4),(8,7)}
theorem n369 {P : G→Prop} (D : Theory P) : ¬P g369 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] true false (by decide) (by decide) (by decide)
def g370 : G := {(1,0),(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(7,2),(7,6),(8,4),(8,5)}
theorem n370 {P : G→Prop} (D : Theory P) : ¬P g370 :=
  lastNode D _ [0,1,2,3,4] [1,2,3] true false (by decide) (by decide) (by decide)
def g371 : G := {(1,8),(2,5),(3,4),(4,3),(5,2),(6,5),(6,7),(7,1),(7,6),(8,3),(8,4)}
theorem n371 {P : G→Prop} (D : Theory P) : ¬P g371 :=
  lastNode D _ [0,1,2,3,6] [0,1,2] true false (by decide) (by decide) (by decide)
def g372 : G := {(1,6),(1,8),(2,6),(3,4),(4,3),(5,7),(6,2),(7,0),(7,5),(8,5),(8,7)}
theorem n372 {P : G→Prop} (D : Theory P) : ¬P g372 :=
  lastNode D _ [0,1,2,3,5] [0,1,2] true false (by decide) (by decide) (by decide)
def g373 : G := {(0,8),(1,6),(2,6),(3,4),(4,3),(5,7),(6,2),(7,1),(7,5),(8,5),(8,7)}
theorem n373 {P : G→Prop} (D : Theory P) : ¬P g373 :=
  lastNode D _ [0,1,2,3,5] [0,1,2] true false (by decide) (by decide) (by decide)
def g374 : G := {(1,6),(1,8),(2,7),(3,4),(4,3),(5,6),(6,5),(7,2),(7,5),(8,3),(8,4)}
theorem n374 {P : G→Prop} (D : Theory P) : ¬P g374 :=
  lastNode D _ [0,1,2,3,5] [0,1,2] true false (by decide) (by decide) (by decide)
def g375 : G := {(1,6),(1,8),(2,3),(3,2),(4,5),(5,4),(6,7),(7,0),(7,6),(8,4),(8,5)}
theorem n375 {P : G→Prop} (D : Theory P) : ¬P g375 :=
  lastNode D _ [0,1,2,4,6] [0,1,2] true false (by decide) (by decide) (by decide)
def g376 : G := {(1,6),(1,8),(2,3),(3,2),(4,5),(5,4),(6,7),(7,6),(7,7),(8,4),(8,5)}
theorem n376 {P : G→Prop} (D : Theory P) : ¬P g376 :=
  lastNode D _ [0,1,2,4,6] [0,1,2] true false (by decide) (by decide) (by decide)
def g377 : G := {(1,6),(1,8),(2,3),(3,2),(4,7),(5,6),(6,5),(7,4),(7,5),(8,4),(8,7)}
theorem n377 {P : G→Prop} (D : Theory P) : ¬P g377 :=
  lastNode D _ [0,1,2,4,5] [0,1,2] true false (by decide) (by decide) (by decide)
def g378 : G := {(0,7),(1,6),(1,8),(2,3),(3,2),(4,5),(5,4),(6,7),(7,6),(8,4),(8,5)}
theorem n378 {P : G→Prop} (D : Theory P) : ¬P g378 :=
  lastNode D _ [0,1,2,4,6] [0,1,2] true false (by decide) (by decide) (by decide)
def g379 : G := {(1,2),(2,1),(3,4),(4,3),(5,6),(5,8),(6,7),(7,5),(7,6),(8,3),(8,4)}
theorem n379 {P : G→Prop} (D : Theory P) : ¬P g379 :=
  lastNode D _ [0,1,3,5,6] [0,1,5] true false (by decide) (by decide) (by decide)
def g380 : G := {(0,4),(0,8),(1,7),(2,3),(3,2),(4,7),(5,6),(6,5),(7,1),(8,5),(8,6)}
theorem n380 {P : G→Prop} (D : Theory P) : ¬P g380 :=
  lastNode D _ [0,1,2,4,5] [0,1,2] true false (by decide) (by decide) (by decide)
def g381 : G := {(0,8),(1,6),(2,6),(3,5),(4,7),(5,3),(6,2),(7,4),(7,5),(8,4),(8,7)}
theorem n381 {P : G→Prop} (D : Theory P) : ¬P g381 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] true false (by decide) (by decide) (by decide)
def g382 : G := {(0,7),(1,6),(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(7,2),(8,4),(8,5)}
theorem n382 {P : G→Prop} (D : Theory P) : ¬P g382 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] true false (by decide) (by decide) (by decide)
def g383 : G := {(0,8),(1,7),(2,7),(3,6),(4,5),(5,4),(6,3),(7,2),(7,6),(8,4),(8,5)}
theorem n383 {P : G→Prop} (D : Theory P) : ¬P g383 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] true false (by decide) (by decide) (by decide)
end Cached8101.CutEight.Certificate
