import PEqualNP.Research.L_meta_8101.L_meta_8101_P10CrownBridge
namespace Cached8101.Cross
open SixCore (core taggedInCore)
attribute [local irreducible] core near vertices pureSigns unusedSigns
set_option maxHeartbeats 950000
variable {K : Candidate} {f : V→OperandId 20}
theorem LabelRoute.groupSector {c U} {D : Packing (tagged f c) (tagged f (!c)) U}
    (r : LabelRoute K f c D) (j) : D.group j⊆sector K c j := by
  intro p pm; obtain ⟨pt,eq⟩:=Finset.mem_filter.mp pm
  exact Finset.mem_inter.mpr ⟨eq ▸ r.member p pt,(Finset.mem_filter.mp pt).1⟩

theorem crownsCollide {c U W big small} {D : Packing (tagged f c) (tagged f (!c)) U}
    {E : Packing (tagged f (!c)) (tagged f (!(!c))) W}
    (C : ActualCrown K f c U D big) (B : ActualCrown K f (!c) W E small)
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (two : 2≤(mixed K f c).card) : False := by
  classical
  obtain ⟨s,sx,j,jx,ne⟩:=Finset.one_lt_card.mp two
  have su:=Finset.mem_sdiff.mp (C.mixedEq.ge sx)
  have ju:=Finset.mem_sdiff.mp (C.mixedEq.ge jx)
  have sw : s∈W:=(Finset.mem_sdiff.mp (B.mixedEq.ge ((mixed_swap K f c).ge sx))).1
  have a:=singleAcross C.route ho pref C.tight C.pool.ge su.1 ju.1 ne.symm ju.2 (C.two j ju.1)
  have b:=Finset.card_le_card (B.route.groupSector s); have h:=B.two s sw; omega

theorem fourMixedCrown {c U big} {D : Packing (tagged f c) (tagged f (!c)) U}
    (C : ActualCrown K f c U D big) (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (four : 4≤(mixed K f c).card) : False := by
  classical
  let W:=U \ pureSigns K f c
  have cnt : 4≤W.card:=by simpa only [W,C.mixedEq] using four
  obtain ⟨s,sw⟩:=Finset.card_pos.mp (show 0<W.card by omega)
  have su:=Finset.mem_sdiff.mp sw
  obtain ⟨p,pg⟩:=C.route.active s su.1
  have hit:=(Finset.mem_inter.mp (C.route.groupSector s pg)).1
  have diff : ¬vertices K.A K.B s⊆sameColor c:=by
    intro sub
    apply su.2; unfold pureSigns; exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (C.route.pool su.1)).1,⟨p,hit⟩,sub⟩
  obtain ⟨q,qs,qc⟩:=Finset.not_subset.mp diff
  have cap:=maxDegree (tagged f c) q
  have lower:=markerDegree C.route ho pref C.tight C.pool.ge su.1 qs (fun eq => qc (mem_sameColor.mpr eq)) 2 C.two
  have sz:=Finset.card_erase_add_one sw
  change 2*(W.erase s).card≤degree (tagged f c) q at lower; omega

theorem fullSquareCrown (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (c)
    (full : ∀b,core K.A K.B b=tagged f b) (k : (paired f).card=9)
    (z : edges (tagged f c) (tagged f (!c))≤13) (pc : (pureSigns K f c).card≤2)
    (five : (pureSigns K f c).card+(mixed K f c).card=5) :
    ∃(U : Finset (OperandId 20)) (D : Packing (tagged f c) (tagged f (!c)) U) (big : OperandId 20),ActualCrown K f c U D big := by
  obtain ⟨U,D,r⟩:=fullRoute K ho pref c (full _)
  have part:=Finset.card_sdiff_add_card_eq_card (pureSubsetFree (K:=K) (f:=f) (c:=c))
  change (mixed K f c).card+_=_ at part
  obtain ⟨b,C⟩:=budgetCrown r ho pref k pc (by omega) z
  exact ⟨U,D,b,C⟩

theorem squareNineRemaining (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (c)
    (k : (paired f).card=9) (a : (core K.A K.B c).card=9) (b : (core K.A K.B (!c)).card=9)
    (e : edges (core K.A K.B c) (core K.A K.B (!c))=12) :
    (pureSigns K f c).card=1 ∧ (pureSigns K f (!c)).card=1 ∧ (mixed K f c).card=5 := by
  have all (s) : (core K.A K.B s).card=(paired f).card := by
    by_cases eq : s=c
    · exact eq ▸ a.trans k.symm
    · exact (boolOpposite (Ne.symm eq)) ▸ b.trans k.symm
  have full (s) : core K.A K.B s=tagged f s:=(Finset.eq_of_subset_of_card_le (taggedInCore ho pref s) (by rw [all,taggedCount ho])).symm
  have z : edges (tagged f c) (tagged f (!c))≤13:=by rw [←full,←full,e]; decide
  have zz : edges (tagged f (!c)) (tagged f (!(!c)))≤13:=by rw [Bool.not_not,symmetric]; exact z
  have p (s) : 0<(pureSigns K f s).card:=by
    obtain ⟨x,xt⟩:=Finset.card_pos.mp (show 0<(tagged f s).card by rw [taggedCount ho,k]; decide)
    obtain ⟨j,jp,_⟩:=corePureSign K ho (taggedInCore ho pref s xt); exact Finset.card_pos.mpr ⟨j,jp⟩
  have lower:=squareTwelve K ho pref all c
  have la:=lower.1 k (by omega)
  have parts:=partsCount K ho c
  have pp:=p c; have qq:=p (!c)
  by_cases three : (mixed K f c).card=3
  · obtain ⟨pa,pb,_⟩:=lower.2.1 k e three
    obtain ⟨U,D,big,C⟩:=fullSquareCrown ho pref c full k z pa.le (by omega)
    obtain ⟨W,E,small,B⟩:=fullSquareCrown ho pref (!c) full k zz pb.le (by rw [mixed_swap]; omega)
    exact (crownsCollide C B ho pref (by omega)).elim
  by_cases four : (mixed K f c).card=4
  · by_cases one : (pureSigns K f c).card=1
    · obtain ⟨U,D,big,C⟩:=fullSquareCrown ho pref c full k z (by omega) (by omega)
      exact (fourMixedCrown C ho pref four.ge).elim
    · obtain ⟨U,D,big,C⟩:=fullSquareCrown ho pref (!c) full k zz (by omega) (by rw [mixed_swap]; omega)
      exact (fourMixedCrown C ho pref (by rw [mixed_swap]; omega)).elim
  omega
end Cached8101.Cross
#print axioms Cached8101.Cross.crownsCollide
#print axioms Cached8101.Cross.squareNineRemaining
