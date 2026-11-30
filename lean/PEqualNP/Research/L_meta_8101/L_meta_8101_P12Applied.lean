import PEqualNP.Research.L_meta_8101.L_meta_8101_P12FourShore
import PEqualNP.Research.L_meta_8101.L_meta_8101_P12QuadCheck
import PEqualNP.Research.L_meta_8101.L_meta_8101_P12SquareTables
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Context
namespace Cached8101.Cross.BlockBudget
open SixCore (core)
open ProfileRoute (h)
attribute [local irreducible] near vertices core pureSigns
set_option maxHeartbeats 1400000
theorem mixWidth {k D r} (v:V3 k 0 D r) : r.t≤max D.y (if D.y≤2 then 3 else 4):=by
  obtain ⟨_,_,_,th,_,hy,_,g2,_,_,g1⟩:=slimOf v
  by_cases q:D.y≤2 <;> simp only [q,if_true,if_false] <;> omega
theorem actualModesTwo (K : Candidate) {f} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    {S} (tight:Matching.TightSet K (paired f).card S) (c:Bool) (two:(mixed K f c).card=2) :
    (activeMix K f c).card≤1 ∨ (activeMix K f (!c)).card≤1 ∨ Allowed K f c 1:=by
  classical
  by_cases lhs:(activeMix K f c).card≤1
  · exact Or.inl lhs
  by_cases rhs:(activeMix K f (!c)).card≤1
  · exact Or.inr (Or.inl rhs)
  right; right
  have sub : activeMix K f (!c)⊆mixed K f (!c):=Finset.filter_subset _ _
  have size:(mixed K f (!c)).card=2:=(congrArg Finset.card (mixed_swap K f c)).trans two
  have eq:=Finset.eq_of_subset_of_card_le sub (by omega)
  intro s sm
  have op:s∈activeMix K f (!c):=by rw [eq,mixed_swap]; exact sm
  exact ⟨by omega,fun _=>mixedOtherCap K ho pref tight sm (Finset.mem_filter.mp op).2⟩

theorem actualFive (K:Candidate) (f) (c):Allowed K f c 5:=by
  intro i im; exact ⟨by omega,fun _=>mixedFive K im⟩

theorem byFour {K f S c k p q m D} (C:State K f S c k 10 10 p q m D)
    (cost:edges (core K.A K.B c) (core K.A K.B (!c))=15) {bank aCap G mode count}
    (ok:BankOK bank aCap k 3 (10-k) 15 (3*(10-k)))
    (mono:BankMon bank (10-k) k D.z (D.y+D.w))
    (price:D.z≤15 ∧ D.y+D.w≤3*(10-k) ∧ min 10 (k+D.w)≤aCap ∧ p≤2)
    (lim:Allowed K f c mode) (cnt:(activeMix K f c).card≤count) (two:count≤2)
    (grid:GridSound G 10 k mode count D)
    (tested:PureTested bank G 10 k (10-k) p (count*max D.y (if D.y≤2 then 3 else 4)) D) : False:=by
  obtain ⟨col,row⟩:=square15Degrees K c C.leftSize C.rightSize cost
  have profile:=fourShore K C.owns C.prefers c ok col row lim C.shared.le
    (by rw [C.rightSize,C.shared]) (by rw [C.allocation]; exact price.1)
    (by rw [C.allocation]; exact price.2.1) (by rw [C.leftSize,C.shared,C.allocation]; exact price.2.2.1)
    (by rw [C.pure]; exact price.2.2.2) rfl (cnt.trans two)
  rw [C.leftSize,C.shared,C.rightSize,C.pure,C.allocation] at profile
  obtain ⟨r,s,l,b,rv,sv,ps,lv,bv,pb,pl,fit,live⟩:=profile
  have v:FourProfile bank 10 k (10-k) mode p count D:=
    ⟨r,s,l,b,rv,sv,ps,lv,bv,fun z=>pb (cnt.trans z),fun z=>pl (by omega),fit,live⟩
  apply noFour v grid mono _ tested
  intro u t uv tv pad pad0
  let W:=max D.y (if D.y≤2 then 3 else 4)
  have ubd:u.t≤W:=mixWidth uv
  have tbd:t.t≤W:=mixWidth tv
  change u.t+t.t≤count*W
  by_cases z:count=0
  · rw [pad (by omega),pad0 z,z]; simp [zero]
  by_cases o:count=1
  · rw [pad (by omega),o]; simpa [zero] using ubd
  have e:count=2:=by omega
  rw [e,two_mul]; omega
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.byFour
