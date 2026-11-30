import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymExceptional
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core vertices

theorem swapUnpaired (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c p h} (pd : p ∈ core K.A K.B c) (unpaired : p ∉ tagged f c)
    (free : h ∈ unusedSigns f) (owns : Owns K.A K.B p h) :
    ∃ g : V → OperandId 20, (∀ v, Owns K.A K.B v (g v)) ∧ PrefersSingles K.A K.B g ∧
      (paired g).card = (paired f).card ∧ unusedSigns g = insert (f p) ((unusedSigns f).erase h) := by
  classical
  let g (v : V) := if v = p then h else f v
  have pc := (coreMem.mp pd).1
  have unique (v) (e : f v = f p) : v = p := by
    by_cases vc : color v = c
    · exact sameOwnerInjective ho (vc.trans pc.symm) e
    · exact (unpaired (Finset.mem_filter.mpr ⟨mem_sameColor.mpr pc,(pairedOnColors c).mpr
        ⟨Finset.mem_image.mpr ⟨p,mem_sameColor.mpr pc,rfl⟩,Finset.mem_image.mpr ⟨v,mem_sameColor.mpr (boolOpposite (Ne.symm vc)),e⟩⟩⟩)).elim
  have go (v) : Owns K.A K.B v (g v) := by
    by_cases eq : v = p
    · simpa [g,eq] using owns
    · simpa [g,eq] using ho v
  have gp : PrefersSingles K.A K.B g := by
    intro v sing
    by_cases eq : v = p
    · exact ((coreMem.mp pd).2 (eq ▸ sing)).elim
    · simpa [g,eq] using pref v sing
  have diff : f p ≠ h := memUnused.mp free p
  have old : f p ∉ unusedSigns f := fun bad => memUnused.mp bad p rfl
  have swapped : unusedSigns g = insert (f p) ((unusedSigns f).erase h) := by
    ext i
    simp only [Finset.mem_insert,Finset.mem_erase,memUnused]
    constructor
    · intro none
      by_cases oi : i = f p
      · exact .inl oi
      · exact .inr ⟨fun eq => none p (by simp [g,eq]),fun v vi => by
          by_cases vp : v = p
          · exact oi ((vp ▸ vi).symm)
          · exact none v (by simpa [g,vp] using vi)⟩
    · intro alt v
      by_cases vp : v = p
      · rcases alt with oi|⟨ih,_⟩
        · simpa [g,vp,oi] using diff.symm
        · simpa [g,vp] using ih.symm
      · rcases alt with oi|⟨_,none⟩
        · simpa [g,vp,oi] using (fun e => vp (unique v e) : f v ≠ f p)
        · simpa [g,vp] using none v
  refine ⟨g,go,gp,?_,swapped⟩
  have size : (unusedSigns g).card = (unusedSigns f).card := by
    rw [swapped,Finset.card_insert_of_notMem (fun z => old (Finset.mem_erase.mp z).2)]
    exact Finset.card_erase_add_one free
  exact (sharedUnusedCount go).symm.trans ((congrArg (·+2) size).trans (sharedUnusedCount ho))

theorem smallCoreDisjoint (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5)
    {c j k h} (fr : Frame K f c j h) (fo : Frame K f (!c) k h)
    (small : (core K.A K.B c).card = 8) (big : 9 ≤ (core K.A K.B (!c)).card) :
    Disjoint (core K.A K.B c) (vertices K.A K.B h) := by
  classical
  apply Finset.disjoint_left.mpr
  intro p pd ph
  have pc := (coreMem.mp pd).1
  have pm : p ∈ sector K c h := Finset.mem_inter.mpr ⟨ph,mem_sameColor.mpr pc⟩
  have noTag : p ∉ tagged f c := fun pt => smallTagOutside K ho pref five fo small big pt ph
  have one := smallMixedWidth K ho pref five fo small big
  have own : Owns K.A K.B p h := ⟨ph,fun q qh qc => Finset.card_le_one.mp one _
    (Finset.mem_inter.mpr ⟨qh,mem_sameColor.mpr (qc.trans pc)⟩) _ pm⟩
  obtain ⟨g,go,gp,count,swap⟩ := swapUnpaired K ho pref pd noTag fr.hu own
  have nextFive := count.trans five
  have u : f p ∈ unusedSigns g := swap ▸ Finset.mem_insert_self _ _
  have ku : k ∈ unusedSigns g := swap ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fo.diff,(Finset.mem_filter.mp fo.jp).1⟩)
  have kd : k ≠ f p := (memUnused.mp (Finset.mem_filter.mp fo.jp).1 p).symm
  have oldBroad := broadOfMixed K ho fo (by simpa only [Bool.not_not] using (show (sector K c h).Nonempty from ⟨p,pm⟩))
  have broad : Broad K g (!c) k (f p) := by
    refine ⟨oldBroad.broad,ku,u,kd,?_⟩
    intro s sf
    obtain ⟨su,notPure⟩ := Finset.mem_sdiff.mp sf
    by_cases sh : s = f p
    · exact .inr sh
    · have er := Finset.mem_erase.mp ((Finset.mem_insert.mp (swap ▸ su)).resolve_left sh)
      have oldFree : s ∈ freeFor K f (!c) := Finset.mem_sdiff.mpr ⟨er.2,fun pure =>
        notPure (Finset.mem_filter.mpr ⟨su,(Finset.mem_filter.mp pure).2⟩)⟩
      exact .inl ((fo.free s oldFree).resolve_right er.1)
  have low := largeNeedsTwoMixed K go gp nextFive broad big (by simpa only [Bool.not_not] using small)
  have sub : core K.A K.B (!c) ∩ vertices K.A K.B (f p) ⊆ sector K (!c) (f p) :=
    fun v hv => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).2,mem_sameColor.mpr (coreMem.mp (Finset.mem_inter.mp hv).1).1⟩
  have two := low.trans (Finset.card_le_card sub)
  have thin := smallExceptionalThin K ho pref five fr fo small big pd ph
  omega
end Cached8101.Restricted
#print axioms Cached8101.Restricted.smallCoreDisjoint

