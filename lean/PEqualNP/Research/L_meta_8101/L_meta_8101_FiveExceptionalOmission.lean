import PEqualNP.Research.L_meta_8101.L_meta_8101_FourSharedExclusion
namespace Cached8101

theorem twoAfterRemoving {D : Finset V} (four : 4 ≤ D.card) (p r : V) :
    2 ≤ ((D.erase p).erase r).card := by
  rw [Finset.card_erase_eq_ite,Finset.card_erase_eq_ite]
  split <;> split <;> omega

/-- Five distinct tag mates cannot handle all omissions using a single
shared backup G and one exceptional omitted vertex H. -/
theorem fiveExceptionalOmission (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) {c : Bool} (five : (tagged f c).card = 5)
    {D G H : Finset V} (core : tagged f c ⊆ D) (tiny : H.card ≤ 1)
    (routes : ∀ p ∈ tagged f c, ∃ m, f m = f p ∧ ∀ q ∈ D.erase p,
      q ∈ near m ∨ q ∈ H ∨ (p ∈ G ∧ q ∉ G)) : False := by
  classical
  let T := tagged f c
  have tf : T.card = 5 := five
  have distinct {p r m n} (pt : p ∈ T) (rt : r ∈ T) (pr : p ≠ r)
      (mp : f m = f p) (nr : f n = f r) : m ≠ n := by
    have pc := mem_sameColor.mp (Finset.mem_filter.mp pt).1
    have rc := mem_sameColor.mp (Finset.mem_filter.mp rt).1
    exact fun eq => pr (sameOwnerInjective ho (pc.trans rc.symm) (mp.symm.trans ((congrArg f eq).trans nr)))
  have outsiders : (T \ G).card ≤ 1 := by
    by_contra! two
    obtain ⟨p,hp,r,hr,pr⟩ := Finset.one_lt_card.mp two
    obtain ⟨pt,pg⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨rt,rg⟩ := Finset.mem_sdiff.mp hr
    obtain ⟨m,mp,mr⟩ := routes p pt
    obtain ⟨n,nr,nn⟩ := routes r rt
    have size := Finset.card_le_card core
    have low := Finset.card_le_card_sdiff_add_card (s := D) (t := H)
    have count := twoAfterRemoving (by omega : 4 ≤ (D \ H).card) p r
    have sub : ((D \ H).erase p).erase r ⊆ near m ∩ near n := by
      intro q hq
      obtain ⟨qr,qp⟩ := Finset.mem_erase.mp hq
      obtain ⟨qp,rem⟩ := Finset.mem_erase.mp qp
      obtain ⟨qd,qh⟩ := Finset.mem_sdiff.mp rem
      exact Finset.mem_inter.mpr
        ⟨(mr q (Finset.mem_erase.mpr ⟨qp,qd⟩)).resolve_right (fun e => e.elim qh (fun g => pg g.1)),
         (nn q (Finset.mem_erase.mpr ⟨qr,qd⟩)).resolve_right (fun e => e.elim qh (fun g => rg g.1))⟩
    have le := (Finset.card_le_card sub).trans (commonSmall m n (distinct pt rt pr mp nr))
    omega
  let R := T ∩ G
  have total := Finset.card_sdiff_add_card_inter T G
  change _ + R.card = _ at total
  have four : 4 ≤ R.card := by omega
  have small := Finset.card_le_card_sdiff_add_card (s := R) (t := H)
  obtain ⟨q,qh,t,th,qt⟩ := Finset.one_lt_card.mp (show 1 < (R \ H).card by omega)
  have room := twoAfterRemoving four q t
  obtain ⟨p,hp,r,hr,pr⟩ := Finset.one_lt_card.mp room
  have inside {x} (hx : x ∈ (R.erase q).erase t) : x ∈ T ∧ q ≠ x ∧ t ≠ x := by
    obtain ⟨xt,hx⟩ := Finset.mem_erase.mp hx
    obtain ⟨xq,xr⟩ := Finset.mem_erase.mp hx
    exact ⟨(Finset.mem_inter.mp xr).1,xq.symm,xt.symm⟩
  obtain ⟨pt,qp,tp⟩ := inside hp
  obtain ⟨rt,qr,tr⟩ := inside hr
  obtain ⟨m,mp,mr⟩ := routes p pt
  obtain ⟨n,nr,nn⟩ := routes r rt
  have overlap {v} (hv : v ∈ R \ H) (vp : v ≠ p) (vr : v ≠ r) : v ∈ near m ∩ near n := by
    obtain ⟨vR,vH⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨vT,vG⟩ := Finset.mem_inter.mp vR
    have vd := core vT
    exact Finset.mem_inter.mpr
      ⟨(mr v (Finset.mem_erase.mpr ⟨vp,vd⟩)).resolve_right (fun e => e.elim vH (fun g => g.2 vG)),
       (nn v (Finset.mem_erase.mpr ⟨vr,vd⟩)).resolve_right (fun e => e.elim vH (fun g => g.2 vG))⟩
  exact qt (Finset.card_le_one.mp (commonSmall m n (distinct pt rt pr mp nr)) q (overlap qh qp qr) t (overlap th tp tr))

end Cached8101
#print axioms Cached8101.fiveExceptionalOmission
