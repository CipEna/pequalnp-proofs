import PEqualNP.Research.L_meta_8101.L_meta_8101_P14MinColumns
namespace Cached8101.Plane21
set_option maxHeartbeats 4000000
def Marked (b a bm u y z x v w:Nat):Prop:=
  let A:=pts a;let B:=pts bm;let U:=pts u;let Y:=pts y
  U⊆A ∧ Y⊆B ∧ A.card=9 ∧ B.card=b ∧ U.card=1 ∧ Y.card=b-8 ∧
    mass (A\U) (B\Y)=z ∧ mass U (B\Y)=x ∧ mass (A\U) Y=v ∧ mass U Y=w
instance (b a bm u y z x v w):Decidable (Marked b a bm u y z x v w):=by unfold Marked;infer_instance
theorem sample9_8_3_3_0 : Marked 9 511 1032833 4 1 8 3 3 0:=by decide +kernel
theorem sample9_7_4_3_0 : Marked 9 16639 494106 16 2 7 4 3 0:=by decide +kernel
theorem sample9_7_3_4_0 : Marked 9 131327 903698 16 2 7 3 4 0:=by decide +kernel
theorem sample10_8_3_4_0 : Marked 10 511 1035904 4 3072 8 3 4 0:=by decide +kernel
theorem sample10_9_3_3_0 : Marked 10 511 1035904 4 17408 9 3 3 0:=by decide +kernel
theorem sample10_10_3_2_0 : Marked 10 511 1035904 4 66560 10 3 2 0:=by decide +kernel
theorem sample10_7_3_5_0 : Marked 10 511 1033731 4 1025 7 3 5 0:=by decide +kernel
theorem sample10_7_3_4_1 : Marked 10 511 1033734 4 1026 7 3 4 1:=by decide +kernel
theorem sample10_8_3_3_1 : Marked 10 511 1033734 4 16386 8 3 3 1:=by decide +kernel
theorem sample10_8_4_3_0 : Marked 10 511 1033734 4 17408 8 4 3 0:=by decide +kernel
theorem sample10_7_4_4_0 : Marked 10 16639 498456 16 4352 7 4 4 0:=by decide +kernel
end Cached8101.Plane21
