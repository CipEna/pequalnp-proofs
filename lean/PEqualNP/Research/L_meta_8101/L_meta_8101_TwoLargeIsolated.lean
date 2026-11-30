import PEqualNP.Research.L_meta_8101.L_meta_8101_ExceptionalRows
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)

theorem hitsWhenLarge (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) {c j h} (fr : Frame K f c j h)
    (large : 10 ≤ (core K.A K.B c).card) (other : 10 ≤ (core K.A K.B (!c)).card) :
    ∃ p ∈ core K.A K.B c, p ∈ vertices K.A K.B h := by
  by_contra! sep
  have om := fullOmissionOfDisjoint K ho pref fr (Finset.disjoint_left.mpr (fun p hp hit => sep p hp hit))
  have small := cleanSmallOpposite K ho pref five om large
  omega

structure Isolated (K : Candidate) (f : V → OperandId 20) (c : Bool) (p : V) : Prop where
  unpaired : p ∈ extraOwners K f c
  clean : Clean K f c ((core K.A K.B c).erase p)
  thin : (sector K (!c) (f p)).card ≤ 1

theorem hasIsolated (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) (c : Bool)
    (large : 10 ≤ (core K.A K.B c).card) (other : 10 ≤ (core K.A K.B (!c)).card) :
    ∃ p, Isolated K f c p := by
  classical
  obtain ⟨j,k,h,fr,fr'⟩ := frames K ho pref five c
  obtain ⟨p,pd,ph⟩ := hitsWhenLarge K ho pref five fr large other
  obtain ⟨q,qd,qh⟩ := hitsWhenLarge K ho pref five fr' other (by simpa only [Bool.not_not] using large)
  have ps : p ∈ sector K c h := Finset.mem_inter.mpr ⟨ph,mem_sameColor.mpr (coreMem.mp pd).1⟩
  have qs : q ∈ sector K (!c) h := Finset.mem_inter.mpr ⟨qh,mem_sameColor.mpr (coreMem.mp qd).1⟩
  have broad := broadOfMixed K ho fr ⟨q,qs⟩
  have broad' := broadOfMixed K ho fr' (by simpa only [Bool.not_not] using (show (sector K c h).Nonempty from ⟨p,ps⟩))
  have one : (sector K c h).card ≤ 1 := by
    by_contra! wide
    have dis := largeAvoidsMixed K ho pref broad' five other (by simp only [Bool.not_not]; omega)
    exact Finset.disjoint_left.mp dis qd qh
  have sole (w) (wc : color w = c) (wh : w ∈ vertices K.A K.B h) : w = p :=
    Finset.card_le_one.mp one w (Finset.mem_inter.mpr ⟨wh,mem_sameColor.mpr wc⟩) p ps
  have clean := cleanErase K ho pref five broad (p := p) (fun w wd wh => sole w (coreMem.mp wd).1 wh)
  have un : p ∉ tagged f c := fun pt =>
    fiveTagCannotOwnUnused K ho pref five pt (memUnused.mp fr.hu)
      ⟨ph,fun w wh wc => sole w (wc.trans (coreMem.mp pd).1) wh⟩
  have er := Finset.card_erase_add_one pd
  refine ⟨p,Finset.mem_sdiff.mpr ⟨pd,un⟩,clean,?_⟩
  exact exceptionalThin K ho pref broad pd ph qs clean (Finset.notMem_erase _ _) (by omega)

end Cached8101.Restricted
#print axioms Cached8101.Restricted.hasIsolated
