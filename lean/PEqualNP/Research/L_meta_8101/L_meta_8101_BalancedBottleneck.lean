import PEqualNP.Research.L_meta_8101.L_meta_8101_CleanVertexOmissions
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core paired near vertices omissions
theorem balancedBottleneck (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c} (fr : SmallFrame K f c) (bal : BalancedPool K f c)
    (six : 6≤(paired f).card)
    (cases : ((core K.A K.B c).card=11 ∧ (core K.A K.B (!c)).card=8 ∧ (activePool K f c).card=5) ∨
      ((core K.A K.B c).card=16 ∧ (core K.A K.B (!c)).card=9 ∧ (activePool K f c).card=6)) : False := by
  classical
  let R := secondary K f c fr.j
  let D := core K.A K.B (!c)
  let O := omissions K (!c)
  let Z := R.biUnion O
  let E := D \ Z
  let W := unpairedCoreSigns K f (!c)
  let U := W.biUnion (sector K (!c))
  let H := cleanRows K f (!c)
  have count := secondaryCount K ho fr
  change R.card + _ + 3 = _ at count
  have sCap (s) (sm : s∈R) : (O s).card≤1 := by
    obtain ⟨sj,sf⟩ := Finset.mem_erase.mp sm
    have su := (Finset.mem_sdiff.mp sf).1
    have sn : s∉pureSigns K f (!c) := fun h => sj (Finset.mem_singleton.mp (fr.unique ▸ h))
    have pool : s∈activePool K f c := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨su,sn⟩)
    have w := bal.wide _ pool
    apply doubleOmitCap; simp only [Bool.not_not]; omega
  have z : Z.card≤R.card := by simpa only [Nat.mul_one] using Finset.card_biUnion_le_card_mul R O 1 sCap
  have split := Finset.card_sdiff_add_card_inter D Z
  have iz : (D ∩ Z).card≤Z.card := Finset.card_le_card Finset.inter_subset_right
  change E.card+_=D.card at split
  have ut : U.card+(paired f).card≤(core K.A K.B c).card := by
    have wc : W.card≤(core K.A K.B c \ tagged f c).card := by
      simp only [W,unpairedCoreSigns,Bool.not_not]; exact Finset.card_image_le
    have rem := Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref c)
    rw [taggedCount ho] at rem
    have many : U.card≤W.card := by
      have cap (s) (sm : s∈W) : (sector K (!c) s).card≤1 := by
        simp only [W,unpairedCoreSigns,Bool.not_not] at sm
        obtain ⟨p,pm,rfl⟩ := Finset.mem_image.mp sm
        exact bal.thin _ (Finset.mem_sdiff.mp pm).1
      simpa only [Nat.mul_one] using Finset.card_biUnion_le_card_mul W _ 1 cap
    omega
  have high : (paired f).card≤D.card := (taggedCount ho (!c)).symm ▸ Finset.card_le_card (taggedInCore ho pref (!c))
  obtain ⟨n,nr,area⟩ := bal.pureArea
  change ((_ = 11 ∧ D.card=8 ∧ _=5) ∨ (_=16 ∧ D.card=9 ∧ _=6)) at cases
  have bare : U.card < D.card := by omega
  obtain ⟨p,pm,pu⟩ := Finset.exists_mem_notMem_of_card_lt_card bare
  obtain ⟨m,mm,mc⟩ := otherOnOwned ho pm
  have subs : E.erase p ⊆ near m := by
    intro q qh; obtain ⟨qp,em⟩ := Finset.mem_erase.mp qh
    obtain ⟨qd,miss⟩ := Finset.mem_sdiff.mp em
    exact (oneCleanVertex K ho pref (coreMem.mp pm).1 pu (boolOpposite (Ne.symm mc)) mm fr.big qd qp).resolve_right miss
  have ub := (Finset.card_le_card subs).trans_eq (nearFive m)
  rw [Finset.card_erase_eq_ite] at ub
  have e6 : E.card≤6 := by split at ub <;> omega
  have uh := Finset.card_sdiff_add_card_inter (tagged f (!c)) U
  change H.card+_= _ at uh
  rw [taggedCount ho] at uh
  have ih : (tagged f (!c) ∩ U).card≤U.card := Finset.card_le_card Finset.inter_subset_right
  have ec := (cleanOutside K ho pref fr).1
  change 2≤H.card → E.card≤3 at ec
  by_cases two : 2≤H.card
  · have := ec two; omega
  · omega

theorem balancedPairImpossible (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c} (six : 6≤(paired f).card)
    (pair : ((core K.A K.B c).card=11 ∧ (core K.A K.B (!c)).card=8) ∨
      ((core K.A K.B c).card=16 ∧ (core K.A K.B (!c)).card=9))
    (pos : ∀ s∈activePool K f c, 0 < (Split.clients K f c s).card) : False := by
  classical
  have dm : 0<(core K.A K.B (!c)).card := by omega
  obtain ⟨p,pm⟩ := Finset.card_pos.mp dm
  obtain ⟨j,jm,_⟩ := corePureSign K ho pm
  have ppos := Finset.card_pos.mpr (show (pureSigns K f (!c)).Nonempty from ⟨j,jm⟩)
  have lim := poolSizeBound K ho pref c
  have trade := productivePoolBudget K ho pref c
  have calcTrade := Finset.sum_le_sum (s := activePool K f c) (fun s sm => clientWitnessTrade K ho (pos s sm))
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,smul_eq_mul] at calcTrade
  have budget := witnessBudget K ho pref c
  have demand := (liftedDemand K ho pref c (Finset.filter_subset _ _ : pencilDestinations K f c ⊆ activePool K f c)).1
  have widths : ((core K.A K.B c).card=11 ∧ (core K.A K.B (!c)).card=8 ∧ (activePool K f c).card=5) ∨
      ((core K.A K.B c).card=16 ∧ (core K.A K.B (!c)).card=9 ∧ (activePool K f c).card=6) := by omega
  have uni := Finset.card_eq_one.mp (show (pureSigns K f (!c)).card=1 by omega)
  obtain ⟨t,one⟩ := uni
  have tm : t∈pureSigns K f (!c) := one ▸ Finset.mem_singleton_self _
  have broad : core K.A K.B (!c) ⊆ sector K (!c) t := by simpa only [one,Finset.singleton_biUnion] using pureCovers K ho (!c)
  have fr : SmallFrame K f c := ⟨t,one,broad.trans Finset.inter_subset_left,pureSubsetFree tm⟩
  exact balancedBottleneck K ho pref fr (balancedWitnessLoad K ho pref (by omega) pos) six widths

theorem noSixteenNine (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (six : 6≤(paired f).card)
    {c} (a : (core K.A K.B c).card=16) (b : (core K.A K.B (!c)).card=9) : False := by
  classical
  apply balancedPairImpossible K ho pref six (.inr ⟨a,b⟩)
  intro s sm
  by_contra! no
  let R := activePool K f c
  let n (t) := (Split.clients K f c t).card
  have demand : (core K.A K.B c).card≤∑ i∈R,n i :=
    (liftedDemand K ho pref c (Finset.filter_subset _ _ : pencilDestinations K f c ⊆ R)).1
  have defect := oneDefect R n 3 (fun i _ => Split.clientsCapacity K ho c i) sm
  obtain ⟨p,pm⟩ := Finset.card_pos.mp (show 0<(core K.A K.B (!c)).card by omega)
  obtain ⟨j,jm,_⟩ := corePureSign K ho pm
  have nz := Finset.card_pos.mpr (show (pureSigns K f (!c)).Nonempty from ⟨j,jm⟩)
  have width := poolSizeBound K ho pref c
  change R.card + _ + 2 ≤ _ at width
  change _ + n s ≥ _ at defect
  change n s≤0 at no
  omega
end Cached8101.Restricted
#print axioms Cached8101.Restricted.noSixteenNine
