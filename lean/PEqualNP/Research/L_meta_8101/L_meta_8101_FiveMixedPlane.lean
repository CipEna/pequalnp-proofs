import PEqualNP.Research.L_meta_8101.L_meta_8101_FiveMixedModel
import PEqualNP.Research.L_meta_8101.L_meta_8101_SixPureTags
namespace Cached8101.FiveSixSeven
open SixCore (core coreMem taggedInCore taggedEquiv glue)

structure Indexing (K : Candidate) (f : V → OperandId 20) (c : Bool) where
  P : Fin 6 ↪ V
  L : Fin 7 ↪ V
  row : ∀ i, P i ∈ core K.A K.B c
  col : ∀ i, L i ∈ core K.A K.B (!c)
  tags : ∀ p, P (ptag p) ∈ tagged f c
  pair : ∀ p, f (L (ltag p)) = f (P (ptag p))
  extraCovers : ∀ w ∈ core K.A K.B (!c) \ tagged f (!c), ∃ r, L (extra r) = w

theorem excludesIndex (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) {c} (six : (core K.A K.B c).card = 6) (ix : Indexing K f c) : False := by
  classical
  let P := ix.P
  let L := ix.L
  obtain ⟨k,kb,clean⟩ := cleanSixTags K ho pref five six
  let edge (q : Fin 6) (w : Fin 7) := plane.Adj (P q) (L w)
  let client (q : Fin 6) (r : Fin 2) := P q ∈ vertices K.A K.B (f (L (extra r)))
  let narrow (p : Fin 5) (r : Fin 2) := client (ptag p) r ∧
    ∀ q, q ≠ ptag p → client q r → edge q (ltag p)
  let fallback (p : Fin 5) := ∀ q, q ≠ ptag p → edge q (ltag p)
  let loc (p : Fin 5) (t : Fin 3) := if t = 0 then narrow p 0 else if t = 1 then narrow p 1 else fallback p
  let m : Model := ⟨edge,client,loc⟩
  have dest {p : Fin 5} {s} (ps : P (ptag p) ∈ vertices K.A K.B s) (nf : s ≠ f (P (ptag p))) :
      s = k ∨ ∃ r, f (L (extra r)) = s := by
    have pc := (coreMem.mp (ix.row (ptag p))).1
    rcases Finset.mem_union.mp (backupSignDestination K ho pref pc ps nf) with free | extraSign
    · exact .inl (clean _ (ix.tags p) s (Finset.mem_sdiff.mp free).1 ps)
    · obtain ⟨w,wu,ws⟩ := Finset.mem_image.mp extraSign
      obtain ⟨r,eq⟩ := ix.extraCovers w wu
      exact .inr ⟨r,(congrArg f eq).trans ws⟩
  apply noModel m
  constructor
  · intro p q l b pq lb
    by_contra! rect
    obtain ⟨pl,pb,ql,qb⟩ := rect
    apply lb
    apply L.injective
    apply Finset.card_le_one.mp (commonSmall (P p) (P q) (P.injective.ne pq))
    · exact Finset.mem_inter.mpr ⟨near_mem.mpr pl,near_mem.mpr ql⟩
    · exact Finset.mem_inter.mpr ⟨near_mem.mpr pb,near_mem.mpr qb⟩
  · intro q p qp
    have pc := (coreMem.mp (ix.row (ptag p))).1
    have qc := (coreMem.mp (ix.row q)).1
    have req : P (ptag p) ∈ nearCover (P q) :=
      mem_nearCover.mpr (.inl ⟨pc.trans qc.symm,P.injective.ne qp.symm⟩)
    obtain ⟨s,sp,ok⟩ := mem_realized K.covers (nearCovers _) (nearMinimal _) req
    have ps := mem_positions.mp sp
    have absent : P q ∉ vertices K.A K.B s := by intro h; have bad := mem_nearCover.mp (ok h); simp at bad
    have adj {w : Fin 7} (hit : L w ∈ vertices K.A K.B s) : edge q w :=
      (mem_nearCover.mp (ok hit)).resolve_left (fun h => negFlip c
        ((coreMem.mp (ix.col w)).1.symm.trans (h.1.trans qc)))
    by_cases own : s = f (P (ptag p))
    · exact .inl (adj (own ▸ (ix.pair p) ▸ (ho (L (ltag p))).1))
    rcases dest (p := p) ps own with sk | ⟨r,rs⟩
    · exact (absent (sk ▸ (Finset.mem_inter.mp (kb (ix.row q))).1)).elim
    · have hit : backupHit m q p r :=
        ⟨by change P (ptag p) ∈ vertices K.A K.B (f (L (extra r))); rwa [rs],
         by change P q ∉ vertices K.A K.B (f (L (extra r))); rwa [rs],
         adj (rs ▸ (ho (L (extra r))).1)⟩
      exact .inr (by fin_cases r <;> first | exact Or.inl hit | exact Or.inr hit)
  · intro p
    let y := L (ltag p)
    let v := P (ptag p)
    have pc := (coreMem.mp (ix.row (ptag p))).1
    have yc := (coreMem.mp (ix.col (ltag p))).1
    have cy : color y ≠ color v := fun e => negFlip c (yc.symm.trans (e.trans pc))
    obtain ⟨s,sp,dis,localize⟩ := backup K.disjoint K.width K.covers v {y} (by simpa using cy)
    have ps := mem_positions.mp sp
    have nf : s ≠ f v := fun eq => Finset.disjoint_left.mp dis (eq ▸ (ix.pair p) ▸ (ho y).1) (Finset.mem_singleton_self _)
    have good {q} (qp : q ≠ ptag p) (qs : P q ∈ vertices K.A K.B s) : edge q (ltag p) := by
      obtain ⟨z,zh,adj⟩ := localize (P q) qs ((coreMem.mp (ix.row q)).1.trans pc.symm) (P.injective.ne qp)
      change plane.Adj (P q) y
      exact (Finset.mem_singleton.mp zh) ▸ adj
    rcases dest (p := p) ps nf with sk | ⟨r,rs⟩
    · have usable : fallback p := fun q qp => good qp (sk ▸ (Finset.mem_inter.mp (kb (ix.row q))).1)
      exact .inr (.inr (by simpa [m,loc] using usable))
    · have usable : narrow p r := by
        refine ⟨?_,?_⟩
        · change v ∈ vertices K.A K.B (f (L (extra r)))
          rwa [rs]
        · intro q qp hit
          apply good qp
          change P q ∈ vertices K.A K.B (f (L (extra r))) at hit
          rwa [rs] at hit
      fin_cases r
      · exact .inl (by simpa [m,loc] using usable)
      · exact .inr (.inl (by simpa [m,loc] using usable))
  · intro p q qp chosen
    exact (show fallback p by simpa [m,loc] using chosen) q qp
  · intro p r chosen
    fin_cases r <;>
      exact (show narrow p _ by simpa [m,loc,Fin.castAdd] using chosen).1
  · intro p q r qp chosen hit
    fin_cases r <;>
      exact (show narrow p _ by simpa [m,loc,Fin.castAdd] using chosen).2 q qp hit

noncomputable def join {n : ℕ} {D T : Finset V} (sub : T ⊆ D) (a : Fin 5 ≃ ↥T) (b : Fin n ≃ ↥(D \ T)) :
    Fin (5+n) ≃ ↥D := finSumFinEquiv.symm.trans ((a.sumCongr b).trans (glue sub))

theorem firstJoin {n : ℕ} {D T : Finset V} (sub : T ⊆ D) (a : Fin 5 ≃ ↥T) (b : Fin n ≃ ↥(D \ T)) (p : Fin 5) :
    (join sub a b (Fin.castAdd n p)).val = (a p).val := by
  change (((a.sumCongr b).trans (glue sub)) (finSumFinEquiv.symm (Fin.castAdd n p))).val = _
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

theorem lastJoin {n : ℕ} {D T : Finset V} (sub : T ⊆ D) (a : Fin 5 ≃ ↥T) (b : Fin n ≃ ↥(D \ T)) (r : Fin n) :
    (join sub a b (Fin.natAdd 5 r)).val = (b r).val := by
  change (((a.sumCongr b).trans (glue sub)) (finSumFinEquiv.symm (Fin.natAdd 5 r))).val = _
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

theorem noSixSeven (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) {c} (six : (core K.A K.B c).card = 6) (seven : (core K.A K.B (!c)).card = 7) : False := by
  classical
  have count (b) := (taggedCount ho b).trans five
  have sub := taggedInCore ho pref c
  have other := taggedInCore ho pref (!c)
  let a := ((tagged f c).orderIsoOfFin (count c)).toEquiv
  let b := a.trans ((taggedEquiv ho c).trans (taggedEquiv ho (!c)).symm)
  let x := (((core K.A K.B c \ tagged f c)).orderIsoOfFin (show _ = 1 by rw [Finset.card_sdiff_of_subset sub,six,count])).toEquiv
  let y := (((core K.A K.B (!c) \ tagged f (!c))).orderIsoOfFin (show _ = 2 by rw [Finset.card_sdiff_of_subset other,seven,count])).toEquiv
  let P := join sub a x
  let L := join other b y
  apply excludesIndex K ho pref five six
  refine {
    P := P.toEmbedding.trans (Function.Embedding.subtype _)
    L := L.toEmbedding.trans (Function.Embedding.subtype _)
    row := fun i => (P i).property
    col := fun i => (L i).property
    tags := ?_
    pair := ?_
    extraCovers := ?_
  }
  · intro p
    change (P (ptag p)).val ∈ tagged f c
    rw [show (P (ptag p)).val = (a p).val from firstJoin ..]
    exact (a p).property
  · intro p
    change f (L (ltag p)).val = f (P (ptag p)).val
    rw [show (P (ptag p)).val = (a p).val from firstJoin ..,
      show (L (ltag p)).val = (b p).val from firstJoin ..]
    exact congrArg Subtype.val ((taggedEquiv ho (!c)).apply_symm_apply ((taggedEquiv ho c) (a p)))
  · intro w wu
    let z : ↥(core K.A K.B (!c) \ tagged f (!c)) := ⟨w,wu⟩
    refine ⟨y.symm z,?_⟩
    change (L (extra (y.symm z))).val = w
    rw [show (L (extra (y.symm z))).val = (y (y.symm z)).val from lastJoin ..,y.apply_symm_apply]
end Cached8101.FiveSixSeven
#print axioms Cached8101.FiveSixSeven.noSixSeven
