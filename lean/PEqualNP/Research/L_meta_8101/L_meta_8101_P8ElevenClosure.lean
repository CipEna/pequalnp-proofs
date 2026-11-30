import PEqualNP.Research.L_meta_8101.L_meta_8101_P8CLayer00
import PEqualNP.Research.L_meta_8101.L_meta_8101_P8Theory
import PEqualNP.Research.L_meta_8101.L_meta_8101_P8ElevenShape
namespace Cached8101.Cross
open SixCore (core coreMem)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 700000
/-- No eleven-crossing nine-by-nine configuration can have nine shared
signs. The sparse alternative uses a checked universal cut certificate. -/
theorem fullyPairedAtLeastTwelve (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (a : (core K.A K.B c).card=9) (b : (core K.A K.B (!c)).card=9)
    (k : (paired f).card=9) : 12≤edges (core K.A K.B c) (core K.A K.B (!c)) := by
  let A:=core K.A K.B c
  let B:=core K.A K.B (!c)
  have ap : A⊆sameColor c:=fun _ h => mem_sameColor.mpr (coreMem.mp h).1
  have bp : B⊆sameColor (!c):=fun _ h => mem_sameColor.mpr (coreMem.mp h).1
  have prev:=nineAtLeastEleven K ho pref a b
  change 11≤edges A B at prev
  change 12≤edges A B
  by_contra! short
  have e : edges A B=11:=by omega
  obtain cols|⟨up,one⟩:=elevenShape ap bp a b e
  · obtain rows|⟨up,one⟩:=elevenShape bp (by simpa only [Bool.not_not] using ap) b a ((symmetric B A).trans e)
    · let I:=tagged f c
      obtain ⟨C⟩:=tagsChart K ho c
      have theory:=Index.actualTheory K C ho pref a b k e.le rows cols
      have cap:=CutNine.Certificate.n1478 theory
      have ic : I.card=9:=(taggedCount ho c).trans k
      let E : Fin 9 ≃ ↥I := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using ic)).symm
      let J : Index C:=⟨⟨fun i => (E i).val,fun _ _ eq => E.injective (Subtype.ext eq)⟩,fun i => (E i).property⟩
      apply cap
      exact ⟨J,fun _ h => (Finset.notMem_empty _ h).elim⟩
    · have lim:=unitalCoreBudget K ho pref (c:=!c) b up (by simpa only [Bool.not_not] using one.le)
      simp only [Bool.not_not] at lim
      omega
  · have lim:=unitalCoreBudget K ho pref a up one.le
    omega
end Cached8101.Cross
#print axioms Cached8101.Cross.fullyPairedAtLeastTwelve
