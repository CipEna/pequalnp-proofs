import PEqualNP.Research.L_meta_8101.L_meta_8101_P8ElevenLive
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core near vertices pureSigns unusedSigns
set_option maxHeartbeats 750000

/-- If every available tag destination is used, its actual tagged members, including those assigned to another label, consume incidences. Otherwise the ordinary packing has one fewer available label. -/
theorem occupiedOrSpare (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (c : Bool) :
    let k:=(paired f).card
    let z:=edges (tagged f c) (tagged f (!c))
    (k≤z+(pureSigns K f c).card) ∨
      2*k+2≤z+2*((liveLabels K f c).card+(unpairedVertices K f c).card) := by
  classical
  let T:=tagged f c
  let M:=tagged f (!c)
  let J:=liveLabels K f c ∪ unpairedCoreSigns K f c
  let H (s : OperandId 20):=T∩vertices K.A K.B s
  have ex (p : V) : ∃s m,p∈T → s∈J ∧ p∈vertices K.A K.B s ∧ m∈M ∧ f m=f p ∧
      ∀q∈T,q∈vertices K.A K.B s → q≠p → q∈near m := by
    by_cases pt : p∈T
    · obtain ⟨s,sm,ps,m,mt,eq,loc⟩:=exposedWitness K ho pref (Finset.Subset.refl T) (Finset.empty_subset (sameColor (!c)))
        (fun _ _ y ym => (Finset.notMem_empty y ym).elim) pt
      have sub:= (Finset.mem_filter.mp sm).1
      have sj : s∈J:=by
        rcases Finset.mem_union.mp sub with fr|ow
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨fr,fun dis => Finset.disjoint_left.mp dis ps (taggedInCore ho pref c pt)⟩)
        · exact Finset.mem_union_right _ ow
      exact ⟨s,m,fun _ => ⟨sj,ps,mt,eq,loc⟩⟩
    · exact ⟨(0,false),p,fun h => (pt h).elim⟩
  choose lab mate h using ex
  let U:=T.image lab
  have uj : U⊆J:=Finset.image_subset_iff.mpr (fun p pt => (h p pt).1)
  have mi : Set.InjOn mate ↑T:=by
    intro p pt q qt eq
    have pc:=mem_sameColor.mp (Finset.mem_filter.mp pt).1
    have qc:=mem_sameColor.mp (Finset.mem_filter.mp qt).1
    exact sameOwnerInjective ho (pc.trans qc.symm)
      ((h p pt).2.2.2.1.symm.trans ((congrArg f eq).trans (h q qt).2.2.2.1))
  let D : Packing T M U:=⟨lab,mate,fun _ pt => Finset.mem_image_of_mem lab pt,
    fun p pt => (h p pt).2.2.1,mi,fun p pt q qt eq ne => (h p pt).2.2.2.2 q qt (eq ▸ (h q qt).2.1) ne⟩
  have k : T.card=(paired f).card:=taggedCount ho c
  dsimp only
  rw [←k]
  change T.card≤edges T M+(pureSigns K f c).card ∨ 2*T.card+2≤edges T M+2*((liveLabels K f c).card+(unpairedVertices K f c).card)
  by_cases eq : U=J
  · left
    have choice (s : OperandId 20) : ∃p,s∈U → p∈T ∧ lab p=s := by
      by_cases sm : s∈U
      · obtain ⟨p,pt,ps⟩:=Finset.mem_image.mp sm
        exact ⟨p,fun _ => ⟨pt,ps⟩⟩
      · exact ⟨0,fun h => (sm h).elim⟩
    choose rep hr using choice
    have nz (s) (sm : s∈U) : rep s∈H s := Finset.mem_inter.mpr
      ⟨(hr s sm).1,by have pv:=(h _ (hr s sm).1).2.1; rwa [(hr s sm).2] at pv⟩
    have upper (s) (sm : s∈U) : (H s).card≤1+degree T (mate (rep s)) := by
      have sub : (H s).erase (rep s)⊆T.filter (fun q => q∈near (mate (rep s))) := by
        intro q qm; obtain ⟨ne,qh⟩:=Finset.mem_erase.mp qm
        obtain ⟨qt,qs⟩:=Finset.mem_inter.mp qh
        exact Finset.mem_filter.mpr ⟨qt,(h _ (hr s sm).1).2.2.2.2 _ qt (by rw [(hr s sm).2]; exact qs) ne⟩
      have le:=Finset.card_le_card sub
      have sz:=Finset.card_erase_add_one (nz s sm)
      change _≤degree T (mate (rep s)) at le; omega
    let g (s : OperandId 20):=mate (rep s)
    have gi : Set.InjOn g ↑U:=by
      intro s sm t tm same
      exact (hr s sm).2.symm.trans ((congrArg lab (mi (hr s sm).1 (hr t tm).1 same)).trans (hr t tm).2)
    have gm : U.image g⊆M:=Finset.image_subset_iff.mpr (fun s sm => (h _ (hr s sm).1).2.2.1)
    have cost : (∑s∈U,degree T (g s))≤edges T M:= by
      rw [←Finset.sum_image gi]
      exact Finset.sum_le_sum_of_subset gm
    have up:=Finset.sum_le_sum upper
    rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Nat.mul_one] at up
    change _≤U.card+∑s∈U,degree T (g s) at up
    let P:=U∩pureSigns K f c
    have pu : P⊆U:=Finset.inter_subset_left
    have cv : T⊆P.biUnion H:=by
      intro p pt
      obtain ⟨s,ps,fr,mem⟩:=corePureSign K ho (taggedInCore ho pref c pt)
      have pv:=(Finset.mem_inter.mp mem).1
      have su : s∈U:=eq ▸ Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨fr,fun dis => Finset.disjoint_left.mp dis pv (taggedInCore ho pref c pt)⟩)
      exact Finset.mem_biUnion.mpr ⟨s,Finset.mem_inter.mpr ⟨su,ps⟩,Finset.mem_inter.mpr ⟨pt,pv⟩⟩
    have demand:=(Finset.card_le_card cv).trans Finset.card_biUnion_le
    have extra:=Finset.sum_le_sum (s:=U \ P) (fun s sm => (show 1≤(H s).card from Finset.card_pos.mpr ⟨rep s,nz s (Finset.mem_sdiff.mp sm).1⟩))
    rw [Finset.sum_const,smul_eq_mul,Nat.mul_one] at extra
    have parts:=Finset.sum_sdiff (f:=fun s => (H s).card) pu
    have card:=Finset.card_sdiff_add_card_eq_card pu
    have pure:=Finset.card_le_card (Finset.inter_subset_right : P⊆pureSigns K f c)
    change P.card≤(pureSigns K f c).card at pure
    omega
  · right
    have lt:=Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨uj,eq⟩)
    have en:=D.energyBounds.1
    have jc:=Finset.card_union_le (liveLabels K f c) (unpairedCoreSigns K f c)
    have os : (unpairedCoreSigns K f c).card≤(unpairedVertices K f c).card:=Finset.card_image_le
    change J.card≤_ at jc
    omega
end Cached8101.Cross
#print axioms Cached8101.Cross.occupiedOrSpare
