import PEqualNP.Research.L_meta_8101.L_meta_8101_ThreeModel
import PEqualNP.Research.L_meta_8101.L_meta_8101_ThreeRup08
namespace Cached8101.ThreeBackup
set_option linter.unusedVariables false
def valn (m : Model) : Nat → Prop
  | 1 => m.edge 0 0
  | 2 => m.edge 0 1
  | 3 => m.edge 1 0
  | 4 => m.edge 1 1
  | 5 => m.edge 0 2
  | 6 => m.edge 1 2
  | 7 => m.edge 0 3
  | 8 => m.edge 1 3
  | 9 => m.edge 0 4
  | 10 => m.edge 1 4
  | 11 => m.edge 0 5
  | 12 => m.edge 1 5
  | 13 => m.edge 0 6
  | 14 => m.edge 1 6
  | 15 => m.edge 2 0
  | 16 => m.edge 2 1
  | 17 => m.edge 2 2
  | 18 => m.edge 2 3
  | 19 => m.edge 2 4
  | 20 => m.edge 2 5
  | 21 => m.edge 2 6
  | 22 => m.edge 3 0
  | 23 => m.edge 3 1
  | 24 => m.edge 3 2
  | 25 => m.edge 3 3
  | 26 => m.edge 3 4
  | 27 => m.edge 3 5
  | 28 => m.edge 3 6
  | 29 => m.edge 4 0
  | 30 => m.edge 4 1
  | 31 => m.edge 4 2
  | 32 => m.edge 4 3
  | 33 => m.edge 4 4
  | 34 => m.edge 4 5
  | 35 => m.edge 4 6
  | 36 => m.edge 5 0
  | 37 => m.edge 5 1
  | 38 => m.edge 5 2
  | 39 => m.edge 5 3
  | 40 => m.edge 5 4
  | 41 => m.edge 5 5
  | 42 => m.edge 5 6
  | 43 => m.edge 6 0
  | 44 => m.edge 6 1
  | 45 => m.edge 6 2
  | 46 => m.edge 6 3
  | 47 => m.edge 6 4
  | 48 => m.edge 6 5
  | 49 => m.edge 6 6
  | 50 => m.edge 7 0
  | 51 => m.edge 7 1
  | 52 => m.edge 7 2
  | 53 => m.edge 7 3
  | 54 => m.edge 7 4
  | 55 => m.edge 7 5
  | 56 => m.edge 7 6
  | 57 => m.client 1 0
  | 58 => m.client 0 0
  | 59 => m.client 1 1
  | 60 => m.client 0 1
  | 61 => m.client 1 2
  | 62 => m.client 0 2
  | 63 => m.client 2 0
  | 64 => m.client 2 1
  | 65 => m.client 2 2
  | 66 => m.client 3 0
  | 67 => m.client 3 1
  | 68 => m.client 3 2
  | 69 => m.client 4 0
  | 70 => m.client 4 1
  | 71 => m.client 4 2
  | 72 => m.client 5 0
  | 73 => m.client 5 1
  | 74 => m.client 5 2
  | 75 => m.client 6 0
  | 76 => m.client 6 1
  | 77 => m.client 6 2
  | 78 => m.client 7 0
  | 79 => m.client 7 1
  | 80 => m.client 7 2
  | 81 => good m 0 0
  | 82 => good m 0 1
  | 83 => good m 0 2
  | 84 => good m 1 0
  | 85 => good m 1 1
  | 86 => good m 1 2
  | 87 => good m 2 0
  | 88 => good m 2 1
  | 89 => good m 2 2
  | 90 => good m 3 0
  | 91 => good m 3 1
  | 92 => good m 3 2
  | _ => False
theorem source0 (m : Model) (h : Conditions m) (h0 : good m 0 0) (h1 : good m 1 0) : Input0 (valn m) := by
  classical
  exact {
    c12 := h.square 0 1 2 3 (by decide) (by decide)
    c14 := h.square 0 1 2 5 (by decide) (by decide)
    c15 := h.square 0 1 2 6 (by decide) (by decide)
    c17 := h.square 0 1 3 5 (by decide) (by decide)
    c18 := h.square 0 1 3 6 (by decide) (by decide)
    c21 := h.square 0 1 5 6 (by decide) (by decide)
    c29 := h.square 0 2 1 3 (by decide) (by decide)
    c31 := h.square 0 2 1 5 (by decide) (by decide)
    c32 := h.square 0 2 1 6 (by decide) (by decide)
    c38 := h.square 0 2 3 5 (by decide) (by decide)
    c39 := h.square 0 2 3 6 (by decide) (by decide)
    c49 := h.square 0 3 1 2 (by decide) (by decide)
    c52 := h.square 0 3 1 5 (by decide) (by decide)
    c53 := h.square 0 3 1 6 (by decide) (by decide)
    c57 := h.square 0 3 2 6 (by decide) (by decide)
    c70 := h.square 0 4 1 2 (by decide) (by decide)
    c71 := h.square 0 4 1 3 (by decide) (by decide)
    c73 := h.square 0 4 1 5 (by decide) (by decide)
    c74 := h.square 0 4 1 6 (by decide) (by decide)
    c75 := h.square 0 4 2 3 (by decide) (by decide)
    c77 := h.square 0 4 2 5 (by decide) (by decide)
    c78 := h.square 0 4 2 6 (by decide) (by decide)
    c80 := h.square 0 4 3 5 (by decide) (by decide)
    c81 := h.square 0 4 3 6 (by decide) (by decide)
    c91 := h.square 0 5 1 2 (by decide) (by decide)
    c92 := h.square 0 5 1 3 (by decide) (by decide)
    c94 := h.square 0 5 1 5 (by decide) (by decide)
    c95 := h.square 0 5 1 6 (by decide) (by decide)
    c96 := h.square 0 5 2 3 (by decide) (by decide)
    c98 := h.square 0 5 2 5 (by decide) (by decide)
    c99 := h.square 0 5 2 6 (by decide) (by decide)
    c101 := h.square 0 5 3 5 (by decide) (by decide)
    c102 := h.square 0 5 3 6 (by decide) (by decide)
    c105 := h.square 0 5 5 6 (by decide) (by decide)
    c112 := h.square 0 6 1 2 (by decide) (by decide)
    c113 := h.square 0 6 1 3 (by decide) (by decide)
    c115 := h.square 0 6 1 5 (by decide) (by decide)
    c116 := h.square 0 6 1 6 (by decide) (by decide)
    c117 := h.square 0 6 2 3 (by decide) (by decide)
    c119 := h.square 0 6 2 5 (by decide) (by decide)
    c120 := h.square 0 6 2 6 (by decide) (by decide)
    c122 := h.square 0 6 3 5 (by decide) (by decide)
    c123 := h.square 0 6 3 6 (by decide) (by decide)
    c126 := h.square 0 6 5 6 (by decide) (by decide)
    c133 := h.square 0 7 1 2 (by decide) (by decide)
    c134 := h.square 0 7 1 3 (by decide) (by decide)
    c136 := h.square 0 7 1 5 (by decide) (by decide)
    c137 := h.square 0 7 1 6 (by decide) (by decide)
    c138 := h.square 0 7 2 3 (by decide) (by decide)
    c140 := h.square 0 7 2 5 (by decide) (by decide)
    c141 := h.square 0 7 2 6 (by decide) (by decide)
    c143 := h.square 0 7 3 5 (by decide) (by decide)
    c144 := h.square 0 7 3 6 (by decide) (by decide)
    c150 := h.square 1 2 0 3 (by decide) (by decide)
    c152 := h.square 1 2 0 5 (by decide) (by decide)
    c153 := h.square 1 2 0 6 (by decide) (by decide)
    c164 := h.square 1 2 3 5 (by decide) (by decide)
    c165 := h.square 1 2 3 6 (by decide) (by decide)
    c170 := h.square 1 3 0 2 (by decide) (by decide)
    c173 := h.square 1 3 0 5 (by decide) (by decide)
    c174 := h.square 1 3 0 6 (by decide) (by decide)
    c183 := h.square 1 3 2 6 (by decide) (by decide)
    c191 := h.square 1 4 0 2 (by decide) (by decide)
    c192 := h.square 1 4 0 3 (by decide) (by decide)
    c193 := h.square 1 4 0 4 (by decide) (by decide)
    c194 := h.square 1 4 0 5 (by decide) (by decide)
    c195 := h.square 1 4 0 6 (by decide) (by decide)
    c201 := h.square 1 4 2 3 (by decide) (by decide)
    c203 := h.square 1 4 2 5 (by decide) (by decide)
    c204 := h.square 1 4 2 6 (by decide) (by decide)
    c206 := h.square 1 4 3 5 (by decide) (by decide)
    c207 := h.square 1 4 3 6 (by decide) (by decide)
    c208 := h.square 1 4 4 5 (by decide) (by decide)
    c212 := h.square 1 5 0 2 (by decide) (by decide)
    c213 := h.square 1 5 0 3 (by decide) (by decide)
    c215 := h.square 1 5 0 5 (by decide) (by decide)
    c216 := h.square 1 5 0 6 (by decide) (by decide)
    c222 := h.square 1 5 2 3 (by decide) (by decide)
    c224 := h.square 1 5 2 5 (by decide) (by decide)
    c225 := h.square 1 5 2 6 (by decide) (by decide)
  }
theorem source1 (m : Model) (h : Conditions m) (h0 : good m 0 0) (h1 : good m 1 0) : Input1 (valn m) := by
  classical
  exact {
    c227 := h.square 1 5 3 5 (by decide) (by decide)
    c228 := h.square 1 5 3 6 (by decide) (by decide)
    c231 := h.square 1 5 5 6 (by decide) (by decide)
    c233 := h.square 1 6 0 2 (by decide) (by decide)
    c234 := h.square 1 6 0 3 (by decide) (by decide)
    c235 := h.square 1 6 0 4 (by decide) (by decide)
    c236 := h.square 1 6 0 5 (by decide) (by decide)
    c237 := h.square 1 6 0 6 (by decide) (by decide)
    c243 := h.square 1 6 2 3 (by decide) (by decide)
    c245 := h.square 1 6 2 5 (by decide) (by decide)
    c246 := h.square 1 6 2 6 (by decide) (by decide)
    c248 := h.square 1 6 3 5 (by decide) (by decide)
    c249 := h.square 1 6 3 6 (by decide) (by decide)
    c250 := h.square 1 6 4 5 (by decide) (by decide)
    c251 := h.square 1 6 4 6 (by decide) (by decide)
    c252 := h.square 1 6 5 6 (by decide) (by decide)
    c254 := h.square 1 7 0 2 (by decide) (by decide)
    c255 := h.square 1 7 0 3 (by decide) (by decide)
    c257 := h.square 1 7 0 5 (by decide) (by decide)
    c258 := h.square 1 7 0 6 (by decide) (by decide)
    c264 := h.square 1 7 2 3 (by decide) (by decide)
    c266 := h.square 1 7 2 5 (by decide) (by decide)
    c267 := h.square 1 7 2 6 (by decide) (by decide)
    c269 := h.square 1 7 3 5 (by decide) (by decide)
    c270 := h.square 1 7 3 6 (by decide) (by decide)
    c274 := h.square 2 3 0 1 (by decide) (by decide)
    c295 := h.square 2 4 0 1 (by decide) (by decide)
    c297 := h.square 2 4 0 3 (by decide) (by decide)
    c298 := h.square 2 4 0 4 (by decide) (by decide)
    c299 := h.square 2 4 0 5 (by decide) (by decide)
    c300 := h.square 2 4 0 6 (by decide) (by decide)
    c302 := h.square 2 4 1 3 (by decide) (by decide)
    c304 := h.square 2 4 1 5 (by decide) (by decide)
    c305 := h.square 2 4 1 6 (by decide) (by decide)
    c310 := h.square 2 4 3 4 (by decide) (by decide)
    c311 := h.square 2 4 3 5 (by decide) (by decide)
    c312 := h.square 2 4 3 6 (by decide) (by decide)
    c313 := h.square 2 4 4 5 (by decide) (by decide)
    c314 := h.square 2 4 4 6 (by decide) (by decide)
    c316 := h.square 2 5 0 1 (by decide) (by decide)
    c318 := h.square 2 5 0 3 (by decide) (by decide)
    c323 := h.square 2 5 1 3 (by decide) (by decide)
    c325 := h.square 2 5 1 5 (by decide) (by decide)
    c326 := h.square 2 5 1 6 (by decide) (by decide)
    c331 := h.square 2 5 3 4 (by decide) (by decide)
    c335 := h.square 2 5 4 6 (by decide) (by decide)
    c337 := h.square 2 6 0 1 (by decide) (by decide)
    c339 := h.square 2 6 0 3 (by decide) (by decide)
    c341 := h.square 2 6 0 5 (by decide) (by decide)
    c342 := h.square 2 6 0 6 (by decide) (by decide)
    c344 := h.square 2 6 1 3 (by decide) (by decide)
    c346 := h.square 2 6 1 5 (by decide) (by decide)
    c347 := h.square 2 6 1 6 (by decide) (by decide)
    c352 := h.square 2 6 3 4 (by decide) (by decide)
    c353 := h.square 2 6 3 5 (by decide) (by decide)
    c354 := h.square 2 6 3 6 (by decide) (by decide)
    c355 := h.square 2 6 4 5 (by decide) (by decide)
    c356 := h.square 2 6 4 6 (by decide) (by decide)
    c358 := h.square 2 7 0 1 (by decide) (by decide)
    c360 := h.square 2 7 0 3 (by decide) (by decide)
    c361 := h.square 2 7 0 4 (by decide) (by decide)
    c362 := h.square 2 7 0 5 (by decide) (by decide)
    c363 := h.square 2 7 0 6 (by decide) (by decide)
    c365 := h.square 2 7 1 3 (by decide) (by decide)
    c367 := h.square 2 7 1 5 (by decide) (by decide)
    c368 := h.square 2 7 1 6 (by decide) (by decide)
    c373 := h.square 2 7 3 4 (by decide) (by decide)
    c376 := h.square 2 7 4 5 (by decide) (by decide)
    c377 := h.square 2 7 4 6 (by decide) (by decide)
    c379 := h.square 3 4 0 1 (by decide) (by decide)
    c380 := h.square 3 4 0 2 (by decide) (by decide)
    c382 := h.square 3 4 0 4 (by decide) (by decide)
    c383 := h.square 3 4 0 5 (by decide) (by decide)
    c384 := h.square 3 4 0 6 (by decide) (by decide)
    c385 := h.square 3 4 1 2 (by decide) (by decide)
    c388 := h.square 3 4 1 5 (by decide) (by decide)
    c389 := h.square 3 4 1 6 (by decide) (by decide)
    c391 := h.square 3 4 2 4 (by decide) (by decide)
    c392 := h.square 3 4 2 5 (by decide) (by decide)
    c393 := h.square 3 4 2 6 (by decide) (by decide)
  }
theorem source2 (m : Model) (h : Conditions m) (h0 : good m 0 0) (h1 : good m 1 0) : Input2 (valn m) := by
  classical
  exact {
    c398 := h.square 3 4 4 6 (by decide) (by decide)
    c400 := h.square 3 5 0 1 (by decide) (by decide)
    c401 := h.square 3 5 0 2 (by decide) (by decide)
    c406 := h.square 3 5 1 2 (by decide) (by decide)
    c412 := h.square 3 5 2 4 (by decide) (by decide)
    c414 := h.square 3 5 2 6 (by decide) (by decide)
    c419 := h.square 3 5 4 6 (by decide) (by decide)
    c421 := h.square 3 6 0 1 (by decide) (by decide)
    c422 := h.square 3 6 0 2 (by decide) (by decide)
    c425 := h.square 3 6 0 5 (by decide) (by decide)
    c426 := h.square 3 6 0 6 (by decide) (by decide)
    c427 := h.square 3 6 1 2 (by decide) (by decide)
    c430 := h.square 3 6 1 5 (by decide) (by decide)
    c431 := h.square 3 6 1 6 (by decide) (by decide)
    c433 := h.square 3 6 2 4 (by decide) (by decide)
    c434 := h.square 3 6 2 5 (by decide) (by decide)
    c435 := h.square 3 6 2 6 (by decide) (by decide)
    c439 := h.square 3 6 4 5 (by decide) (by decide)
    c440 := h.square 3 6 4 6 (by decide) (by decide)
    c442 := h.square 3 7 0 1 (by decide) (by decide)
    c443 := h.square 3 7 0 2 (by decide) (by decide)
    c446 := h.square 3 7 0 5 (by decide) (by decide)
    c447 := h.square 3 7 0 6 (by decide) (by decide)
    c448 := h.square 3 7 1 2 (by decide) (by decide)
    c451 := h.square 3 7 1 5 (by decide) (by decide)
    c452 := h.square 3 7 1 6 (by decide) (by decide)
    c454 := h.square 3 7 2 4 (by decide) (by decide)
    c456 := h.square 3 7 2 6 (by decide) (by decide)
    c460 := h.square 3 7 4 5 (by decide) (by decide)
    c461 := h.square 3 7 4 6 (by decide) (by decide)
    c463 := h.square 4 5 0 1 (by decide) (by decide)
    c465 := h.square 4 5 0 3 (by decide) (by decide)
    c466 := h.square 4 5 0 4 (by decide) (by decide)
    c467 := h.square 4 5 0 5 (by decide) (by decide)
    c468 := h.square 4 5 0 6 (by decide) (by decide)
    c470 := h.square 4 5 1 3 (by decide) (by decide)
    c472 := h.square 4 5 1 5 (by decide) (by decide)
    c473 := h.square 4 5 1 6 (by decide) (by decide)
    c474 := h.square 4 5 2 3 (by decide) (by decide)
    c475 := h.square 4 5 2 4 (by decide) (by decide)
    c476 := h.square 4 5 2 5 (by decide) (by decide)
    c477 := h.square 4 5 2 6 (by decide) (by decide)
    c478 := h.square 4 5 3 4 (by decide) (by decide)
    c479 := h.square 4 5 3 5 (by decide) (by decide)
    c480 := h.square 4 5 3 6 (by decide) (by decide)
    c481 := h.square 4 5 4 5 (by decide) (by decide)
    c482 := h.square 4 5 4 6 (by decide) (by decide)
    c484 := h.square 4 6 0 1 (by decide) (by decide)
    c485 := h.square 4 6 0 2 (by decide) (by decide)
    c486 := h.square 4 6 0 3 (by decide) (by decide)
    c487 := h.square 4 6 0 4 (by decide) (by decide)
    c488 := h.square 4 6 0 5 (by decide) (by decide)
    c489 := h.square 4 6 0 6 (by decide) (by decide)
    c490 := h.square 4 6 1 2 (by decide) (by decide)
    c491 := h.square 4 6 1 3 (by decide) (by decide)
    c493 := h.square 4 6 1 5 (by decide) (by decide)
    c494 := h.square 4 6 1 6 (by decide) (by decide)
    c495 := h.square 4 6 2 3 (by decide) (by decide)
    c496 := h.square 4 6 2 4 (by decide) (by decide)
    c497 := h.square 4 6 2 5 (by decide) (by decide)
    c498 := h.square 4 6 2 6 (by decide) (by decide)
    c499 := h.square 4 6 3 4 (by decide) (by decide)
    c500 := h.square 4 6 3 5 (by decide) (by decide)
    c501 := h.square 4 6 3 6 (by decide) (by decide)
    c502 := h.square 4 6 4 5 (by decide) (by decide)
    c503 := h.square 4 6 4 6 (by decide) (by decide)
    c504 := h.square 4 6 5 6 (by decide) (by decide)
    c505 := h.square 4 7 0 1 (by decide) (by decide)
    c506 := h.square 4 7 0 2 (by decide) (by decide)
    c507 := h.square 4 7 0 3 (by decide) (by decide)
    c508 := h.square 4 7 0 4 (by decide) (by decide)
    c509 := h.square 4 7 0 5 (by decide) (by decide)
    c510 := h.square 4 7 0 6 (by decide) (by decide)
    c511 := h.square 4 7 1 2 (by decide) (by decide)
    c514 := h.square 4 7 1 5 (by decide) (by decide)
    c515 := h.square 4 7 1 6 (by decide) (by decide)
    c516 := h.square 4 7 2 3 (by decide) (by decide)
    c517 := h.square 4 7 2 4 (by decide) (by decide)
    c518 := h.square 4 7 2 5 (by decide) (by decide)
    c519 := h.square 4 7 2 6 (by decide) (by decide)
  }
theorem source3 (m : Model) (h : Conditions m) (h0 : good m 0 0) (h1 : good m 1 0) : Input3 (valn m) := by
  classical
  exact {
    c520 := h.square 4 7 3 4 (by decide) (by decide)
    c521 := h.square 4 7 3 5 (by decide) (by decide)
    c522 := h.square 4 7 3 6 (by decide) (by decide)
    c523 := h.square 4 7 4 5 (by decide) (by decide)
    c524 := h.square 4 7 4 6 (by decide) (by decide)
    c526 := h.square 5 6 0 1 (by decide) (by decide)
    c527 := h.square 5 6 0 2 (by decide) (by decide)
    c528 := h.square 5 6 0 3 (by decide) (by decide)
    c530 := h.square 5 6 0 5 (by decide) (by decide)
    c531 := h.square 5 6 0 6 (by decide) (by decide)
    c532 := h.square 5 6 1 2 (by decide) (by decide)
    c533 := h.square 5 6 1 3 (by decide) (by decide)
    c535 := h.square 5 6 1 5 (by decide) (by decide)
    c536 := h.square 5 6 1 6 (by decide) (by decide)
    c537 := h.square 5 6 2 3 (by decide) (by decide)
    c538 := h.square 5 6 2 4 (by decide) (by decide)
    c539 := h.square 5 6 2 5 (by decide) (by decide)
    c540 := h.square 5 6 2 6 (by decide) (by decide)
    c541 := h.square 5 6 3 4 (by decide) (by decide)
    c542 := h.square 5 6 3 5 (by decide) (by decide)
    c543 := h.square 5 6 3 6 (by decide) (by decide)
    c544 := h.square 5 6 4 5 (by decide) (by decide)
    c545 := h.square 5 6 4 6 (by decide) (by decide)
    c546 := h.square 5 6 5 6 (by decide) (by decide)
    c547 := h.square 5 7 0 1 (by decide) (by decide)
    c549 := h.square 5 7 0 3 (by decide) (by decide)
    c551 := h.square 5 7 0 5 (by decide) (by decide)
    c552 := h.square 5 7 0 6 (by decide) (by decide)
    c556 := h.square 5 7 1 5 (by decide) (by decide)
    c557 := h.square 5 7 1 6 (by decide) (by decide)
    c558 := h.square 5 7 2 3 (by decide) (by decide)
    c559 := h.square 5 7 2 4 (by decide) (by decide)
    c560 := h.square 5 7 2 5 (by decide) (by decide)
    c561 := h.square 5 7 2 6 (by decide) (by decide)
    c562 := h.square 5 7 3 4 (by decide) (by decide)
    c563 := h.square 5 7 3 5 (by decide) (by decide)
    c564 := h.square 5 7 3 6 (by decide) (by decide)
    c565 := h.square 5 7 4 5 (by decide) (by decide)
    c566 := h.square 5 7 4 6 (by decide) (by decide)
    c568 := h.square 6 7 0 1 (by decide) (by decide)
    c569 := h.square 6 7 0 2 (by decide) (by decide)
    c570 := h.square 6 7 0 3 (by decide) (by decide)
    c571 := h.square 6 7 0 4 (by decide) (by decide)
    c572 := h.square 6 7 0 5 (by decide) (by decide)
    c573 := h.square 6 7 0 6 (by decide) (by decide)
    c574 := h.square 6 7 1 2 (by decide) (by decide)
    c575 := h.square 6 7 1 3 (by decide) (by decide)
    c577 := h.square 6 7 1 5 (by decide) (by decide)
    c578 := h.square 6 7 1 6 (by decide) (by decide)
    c579 := h.square 6 7 2 3 (by decide) (by decide)
    c580 := h.square 6 7 2 4 (by decide) (by decide)
    c581 := h.square 6 7 2 5 (by decide) (by decide)
    c582 := h.square 6 7 2 6 (by decide) (by decide)
    c583 := h.square 6 7 3 4 (by decide) (by decide)
    c584 := h.square 6 7 3 5 (by decide) (by decide)
    c585 := h.square 6 7 3 6 (by decide) (by decide)
    c586 := h.square 6 7 4 5 (by decide) (by decide)
    c587 := h.square 6 7 4 6 (by decide) (by decide)
    c625 := (h.supply 0 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c626 := (h.supply 0 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c627 := (h.supply 0 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c628 := (h.supply 0 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c629 := (h.supply 0 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c630 := (h.supply 0 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c631 := (h.supply 0 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c632 := (h.supply 0 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c633 := (h.supply 0 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c648 := (h.supply 0 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c649 := (h.supply 0 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c652 := (h.supply 0 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c653 := (h.supply 0 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c654 := (h.supply 0 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c655 := (h.supply 0 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c656 := (h.supply 0 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c657 := (h.supply 0 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c658 := (h.supply 0 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c659 := (h.supply 0 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c660 := (h.supply 0 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c702 := (h.supply 1 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c704 := (h.supply 1 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
  }
theorem source4 (m : Model) (h : Conditions m) (h0 : good m 0 0) (h1 : good m 1 0) : Input4 (valn m) := by
  classical
  exact {
    c705 := (h.supply 1 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c706 := (h.supply 1 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c707 := (h.supply 1 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c708 := (h.supply 1 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c709 := (h.supply 1 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c710 := (h.supply 1 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c711 := (h.supply 1 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c712 := (h.supply 1 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c713 := (h.supply 1 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c714 := (h.supply 1 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c718 := (h.supply 1 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c720 := (h.supply 1 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c728 := (h.supply 1 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c733 := (h.supply 1 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c734 := (h.supply 1 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c735 := (h.supply 1 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c736 := (h.supply 1 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c737 := (h.supply 1 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c738 := (h.supply 1 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c739 := (h.supply 1 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c740 := (h.supply 1 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c741 := (h.supply 1 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c742 := (h.supply 1 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c744 := (h.supply 1 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c769 := (h.supply 2 0 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c770 := (h.supply 2 0 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c771 := (h.supply 2 0 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c772 := (h.supply 2 0 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c773 := (h.supply 2 0 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c774 := (h.supply 2 0 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c775 := (h.supply 2 0 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c776 := (h.supply 2 0 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c777 := (h.supply 2 0 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c796 := (h.supply 2 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c797 := (h.supply 2 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c798 := (h.supply 2 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c799 := (h.supply 2 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c800 := (h.supply 2 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c801 := (h.supply 2 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c802 := (h.supply 2 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c803 := (h.supply 2 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c804 := (h.supply 2 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c806 := (h.supply 2 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c807 := (h.supply 2 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c808 := (h.supply 2 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c809 := (h.supply 2 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c810 := (h.supply 2 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c812 := (h.supply 2 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c813 := (h.supply 2 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c818 := (h.supply 2 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c819 := (h.supply 2 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c821 := (h.supply 2 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c822 := (h.supply 2 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c827 := (h.supply 2 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c828 := (h.supply 2 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c830 := (h.supply 2 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c831 := (h.supply 2 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c845 := (h.supply 3 0 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c850 := (h.supply 3 0 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c851 := (h.supply 3 0 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c852 := (h.supply 3 0 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c853 := (h.supply 3 0 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c854 := (h.supply 3 0 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c855 := (h.supply 3 0 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c857 := (h.supply 3 0 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c877 := (h.supply 3 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c878 := (h.supply 3 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c880 := (h.supply 3 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c881 := (h.supply 3 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c882 := (h.supply 3 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c883 := (h.supply 3 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c884 := (h.supply 3 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c887 := (h.supply 3 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c888 := (h.supply 3 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c889 := (h.supply 3 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c890 := (h.supply 3 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c891 := (h.supply 3 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c892 := (h.supply 3 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c893 := (h.supply 3 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c894 := (h.supply 3 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
  }
theorem source5 (m : Model) (h : Conditions m) (h0 : good m 0 0) (h1 : good m 1 0) : Input5 (valn m) := by
  classical
  exact {
    c896 := (h.supply 3 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c898 := (h.supply 3 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c899 := (h.supply 3 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c900 := (h.supply 3 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c902 := (h.supply 3 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c903 := (h.supply 3 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c911 := (h.supply 3 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c931 := (h.supply 4 0 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c932 := (h.supply 4 0 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c933 := (h.supply 4 0 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c934 := (h.supply 4 0 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c937 := (h.supply 4 0 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c939 := (h.supply 4 0 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c958 := (h.supply 4 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c959 := (h.supply 4 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c960 := (h.supply 4 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c961 := (h.supply 4 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c963 := (h.supply 4 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c964 := (h.supply 4 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c965 := (h.supply 4 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c966 := (h.supply 4 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c968 := (h.supply 4 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c969 := (h.supply 4 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c970 := (h.supply 4 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c972 := (h.supply 4 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c973 := (h.supply 4 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c974 := (h.supply 4 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c975 := (h.supply 4 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c978 := (h.supply 4 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c982 := (h.supply 4 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c984 := (h.supply 4 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c985 := (h.supply 4 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c986 := (h.supply 4 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c987 := (h.supply 4 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c988 := (h.supply 4 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c990 := (h.supply 4 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c991 := (h.supply 4 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c992 := (h.supply 4 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c993 := (h.supply 4 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c996 := (h.supply 4 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c999 := (h.supply 4 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1000 := (h.supply 4 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1001 := (h.supply 4 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c1002 := (h.supply 4 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1005 := (h.supply 4 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1009 := (h.supply 4 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1011 := (h.supply 4 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1012 := (h.supply 4 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1013 := (h.supply 4 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c1014 := (h.supply 4 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1015 := (h.supply 4 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1017 := (h.supply 4 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1018 := (h.supply 4 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1019 := (h.supply 4 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c1020 := (h.supply 4 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1039 := (h.supply 5 0 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1040 := (h.supply 5 0 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c1041 := (h.supply 5 0 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1042 := (h.supply 5 0 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1045 := (h.supply 5 0 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1046 := (h.supply 5 0 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c1047 := (h.supply 5 0 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1066 := (h.supply 5 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1067 := (h.supply 5 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c1068 := (h.supply 5 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1069 := (h.supply 5 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1071 := (h.supply 5 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1072 := (h.supply 5 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1073 := (h.supply 5 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c1074 := (h.supply 5 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1076 := (h.supply 5 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c1077 := (h.supply 5 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1078 := (h.supply 5 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1080 := (h.supply 5 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1081 := (h.supply 5 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1082 := (h.supply 5 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c1083 := (h.supply 5 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1086 := (h.supply 5 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1090 := (h.supply 5 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1092 := (h.supply 5 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
  }
theorem source6 (m : Model) (h : Conditions m) (h0 : good m 0 0) (h1 : good m 1 0) : Input6 (valn m) := by
  classical
  exact {
    c1093 := (h.supply 5 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1094 := (h.supply 5 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c1095 := (h.supply 5 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1096 := (h.supply 5 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1098 := (h.supply 5 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1099 := (h.supply 5 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1101 := (h.supply 5 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1103 := (h.supply 5 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c1104 := (h.supply 5 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1105 := (h.supply 5 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1107 := (h.supply 5 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1108 := (h.supply 5 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1109 := (h.supply 5 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c1110 := (h.supply 5 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1113 := (h.supply 5 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1117 := (h.supply 5 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1119 := (h.supply 5 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1125 := (h.supply 5 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1126 := (h.supply 5 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1127 := (h.supply 5 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c1128 := (h.supply 5 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1147 := (h.supply 6 0 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1148 := (h.supply 6 0 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c1149 := (h.supply 6 0 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1150 := (h.supply 6 0 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1152 := (h.supply 6 0 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1153 := (h.supply 6 0 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1154 := (h.supply 6 0 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c1155 := (h.supply 6 0 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1174 := (h.supply 6 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1175 := (h.supply 6 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c1176 := (h.supply 6 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1177 := (h.supply 6 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1179 := (h.supply 6 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1180 := (h.supply 6 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1181 := (h.supply 6 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c1182 := (h.supply 6 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1184 := (h.supply 6 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c1185 := (h.supply 6 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1186 := (h.supply 6 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1188 := (h.supply 6 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1189 := (h.supply 6 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1190 := (h.supply 6 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c1191 := (h.supply 6 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1198 := (h.supply 6 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1200 := (h.supply 6 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1201 := (h.supply 6 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1202 := (h.supply 6 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c1203 := (h.supply 6 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1204 := (h.supply 6 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1206 := (h.supply 6 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1207 := (h.supply 6 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1208 := (h.supply 6 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c1209 := (h.supply 6 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1211 := (h.supply 6 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c1212 := (h.supply 6 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1213 := (h.supply 6 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1215 := (h.supply 6 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1216 := (h.supply 6 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1217 := (h.supply 6 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c1218 := (h.supply 6 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1225 := (h.supply 6 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1227 := (h.supply 6 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1228 := (h.supply 6 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1229 := (h.supply 6 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c1230 := (h.supply 6 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1231 := (h.supply 6 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1233 := (h.supply 6 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1234 := (h.supply 6 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1236 := (h.supply 6 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1255 := (h.supply 7 0 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1256 := (h.supply 7 0 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c1257 := (h.supply 7 0 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1258 := (h.supply 7 0 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1260 := (h.supply 7 0 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1261 := (h.supply 7 0 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1262 := (h.supply 7 0 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c1263 := (h.supply 7 0 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1282 := (h.supply 7 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1283 := (h.supply 7 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
  }
theorem source7 (m : Model) (h : Conditions m) (h0 : good m 0 0) (h1 : good m 1 0) : Input7 (valn m) := by
  classical
  exact {
    c1284 := (h.supply 7 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1285 := (h.supply 7 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1287 := (h.supply 7 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1288 := (h.supply 7 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1289 := (h.supply 7 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c1290 := (h.supply 7 1 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1293 := (h.supply 7 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1294 := (h.supply 7 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1296 := (h.supply 7 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1297 := (h.supply 7 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1298 := (h.supply 7 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c1299 := (h.supply 7 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1306 := (h.supply 7 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1308 := (h.supply 7 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1309 := (h.supply 7 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1310 := (h.supply 7 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c1311 := (h.supply 7 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1312 := (h.supply 7 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1314 := (h.supply 7 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1315 := (h.supply 7 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1316 := (h.supply 7 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c1317 := (h.supply 7 2 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1319 := (h.supply 7 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c1320 := (h.supply 7 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1321 := (h.supply 7 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1322 := (h.supply 7 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c1323 := (h.supply 7 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1324 := (h.supply 7 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1325 := (h.supply 7 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c1326 := (h.supply 7 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1335 := (h.supply 7 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.1)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1336 := (h.supply 7 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1337 := (h.supply 7 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.1)))))
    c1338 := (h.supply 7 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1339 := (h.supply 7 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1341 := (h.supply 7 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.1))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1342 := (h.supply 7 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.1)))))
    c1344 := (h.supply 7 3 (by decide)).elim Or.inl (fun ex => (three ex).elim (fun z => Or.inr (Or.inl z.2.2)) (fun alt => alt.elim (fun z => Or.inr (Or.inr (Or.inl z.2.2))) (fun z => Or.inr (Or.inr (Or.inr z.2.2)))))
    c1346 := or_iff_not_imp_left.mpr (fun z => (Classical.byContradiction z : good m 0 0).1)
    c1347 := if z : good m 0 0 then (if c : m.client 1 0 then Or.inr (Or.inr (z.2 1 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1348 := if z : good m 0 0 then (if c : m.client 2 0 then Or.inr (Or.inr (z.2 2 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1349 := if z : good m 0 0 then (if c : m.client 3 0 then Or.inr (Or.inr (z.2 3 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1350 := if z : good m 0 0 then (if c : m.client 4 0 then Or.inr (Or.inr (z.2 4 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1351 := if z : good m 0 0 then (if c : m.client 5 0 then Or.inr (Or.inr (z.2 5 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1352 := if z : good m 0 0 then (if c : m.client 6 0 then Or.inr (Or.inr (z.2 6 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1353 := if z : good m 0 0 then (if c : m.client 7 0 then Or.inr (Or.inr (z.2 7 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1371 := or_iff_not_imp_left.mpr (fun z => (Classical.byContradiction z : good m 1 0).1)
    c1372 := if z : good m 1 0 then (if c : m.client 0 0 then Or.inr (Or.inr (z.2 0 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1373 := if z : good m 1 0 then (if c : m.client 2 0 then Or.inr (Or.inr (z.2 2 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1374 := if z : good m 1 0 then (if c : m.client 3 0 then Or.inr (Or.inr (z.2 3 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1375 := if z : good m 1 0 then (if c : m.client 4 0 then Or.inr (Or.inr (z.2 4 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1376 := if z : good m 1 0 then (if c : m.client 5 0 then Or.inr (Or.inr (z.2 5 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1377 := if z : good m 1 0 then (if c : m.client 6 0 then Or.inr (Or.inr (z.2 6 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1378 := if z : good m 1 0 then (if c : m.client 7 0 then Or.inr (Or.inr (z.2 7 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1395 := three (h.located 2)
    c1396 := or_iff_not_imp_left.mpr (fun z => (Classical.byContradiction z : good m 2 0).1)
    c1397 := if z : good m 2 0 then (if c : m.client 0 0 then Or.inr (Or.inr (z.2 0 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1398 := if z : good m 2 0 then (if c : m.client 1 0 then Or.inr (Or.inr (z.2 1 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1400 := if z : good m 2 0 then (if c : m.client 4 0 then Or.inr (Or.inr (z.2 4 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1403 := if z : good m 2 0 then (if c : m.client 7 0 then Or.inr (Or.inr (z.2 7 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1404 := or_iff_not_imp_left.mpr (fun z => (Classical.byContradiction z : good m 2 1).1)
    c1405 := if z : good m 2 1 then (if c : m.client 0 1 then Or.inr (Or.inr (z.2 0 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1406 := if z : good m 2 1 then (if c : m.client 1 1 then Or.inr (Or.inr (z.2 1 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1407 := if z : good m 2 1 then (if c : m.client 3 1 then Or.inr (Or.inr (z.2 3 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1408 := if z : good m 2 1 then (if c : m.client 4 1 then Or.inr (Or.inr (z.2 4 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1409 := if z : good m 2 1 then (if c : m.client 5 1 then Or.inr (Or.inr (z.2 5 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1410 := if z : good m 2 1 then (if c : m.client 6 1 then Or.inr (Or.inr (z.2 6 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1411 := if z : good m 2 1 then (if c : m.client 7 1 then Or.inr (Or.inr (z.2 7 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1412 := or_iff_not_imp_left.mpr (fun z => (Classical.byContradiction z : good m 2 2).1)
    c1413 := if z : good m 2 2 then (if c : m.client 0 2 then Or.inr (Or.inr (z.2 0 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1414 := if z : good m 2 2 then (if c : m.client 1 2 then Or.inr (Or.inr (z.2 1 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1415 := if z : good m 2 2 then (if c : m.client 3 2 then Or.inr (Or.inr (z.2 3 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1416 := if z : good m 2 2 then (if c : m.client 4 2 then Or.inr (Or.inr (z.2 4 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1417 := if z : good m 2 2 then (if c : m.client 5 2 then Or.inr (Or.inr (z.2 5 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1418 := if z : good m 2 2 then (if c : m.client 6 2 then Or.inr (Or.inr (z.2 6 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1419 := if z : good m 2 2 then (if c : m.client 7 2 then Or.inr (Or.inr (z.2 7 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1420 := three (h.located 3)
    c1421 := or_iff_not_imp_left.mpr (fun z => (Classical.byContradiction z : good m 3 0).1)
    c1422 := if z : good m 3 0 then (if c : m.client 0 0 then Or.inr (Or.inr (z.2 0 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1423 := if z : good m 3 0 then (if c : m.client 1 0 then Or.inr (Or.inr (z.2 1 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
  }
theorem source8 (m : Model) (h : Conditions m) (h0 : good m 0 0) (h1 : good m 1 0) : Input8 (valn m) := by
  classical
  exact {
    c1427 := if z : good m 3 0 then (if c : m.client 6 0 then Or.inr (Or.inr (z.2 6 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1428 := if z : good m 3 0 then (if c : m.client 7 0 then Or.inr (Or.inr (z.2 7 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1429 := or_iff_not_imp_left.mpr (fun z => (Classical.byContradiction z : good m 3 1).1)
    c1430 := if z : good m 3 1 then (if c : m.client 0 1 then Or.inr (Or.inr (z.2 0 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1431 := if z : good m 3 1 then (if c : m.client 1 1 then Or.inr (Or.inr (z.2 1 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1432 := if z : good m 3 1 then (if c : m.client 2 1 then Or.inr (Or.inr (z.2 2 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1433 := if z : good m 3 1 then (if c : m.client 4 1 then Or.inr (Or.inr (z.2 4 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1434 := if z : good m 3 1 then (if c : m.client 5 1 then Or.inr (Or.inr (z.2 5 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1435 := if z : good m 3 1 then (if c : m.client 6 1 then Or.inr (Or.inr (z.2 6 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1436 := if z : good m 3 1 then (if c : m.client 7 1 then Or.inr (Or.inr (z.2 7 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1437 := or_iff_not_imp_left.mpr (fun z => (Classical.byContradiction z : good m 3 2).1)
    c1438 := if z : good m 3 2 then (if c : m.client 0 2 then Or.inr (Or.inr (z.2 0 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1439 := if z : good m 3 2 then (if c : m.client 1 2 then Or.inr (Or.inr (z.2 1 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1440 := if z : good m 3 2 then (if c : m.client 2 2 then Or.inr (Or.inr (z.2 2 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1441 := if z : good m 3 2 then (if c : m.client 4 2 then Or.inr (Or.inr (z.2 4 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1442 := if z : good m 3 2 then (if c : m.client 5 2 then Or.inr (Or.inr (z.2 5 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1443 := if z : good m 3 2 then (if c : m.client 6 2 then Or.inr (Or.inr (z.2 6 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1444 := if z : good m 3 2 then (if c : m.client 7 2 then Or.inr (Or.inr (z.2 7 (by decide) c)) else Or.inr (Or.inl c)) else Or.inl z
    c1445 := three (h.incoming 4)
    c1446 := three (h.incoming 5)
    c1447 := three (h.incoming 6)
    c1448 := three (h.incoming 7)
    c1449 := h0
    c1450 := h1
  }
theorem fixedConflict (m : Model) (h : Conditions m) (h0 : good m 0 0) (h1 : good m 1 0) : False :=
  propositionalConflict (valn m) ⟨source0 m h h0 h1, source1 m h h0 h1, source2 m h h0 h1, source3 m h h0 h1, source4 m h h0 h1, source5 m h h0 h1, source6 m h h0 h1, source7 m h h0 h1, source8 m h h0 h1⟩
end Cached8101.ThreeBackup
#print axioms Cached8101.ThreeBackup.fixedConflict
