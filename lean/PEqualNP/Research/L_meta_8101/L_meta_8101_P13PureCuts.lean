import PEqualNP.Research.L_meta_8101.L_meta_8101_P13ClearOmit
import PEqualNP.Research.L_meta_8101.L_meta_8101_P12SquareTables
namespace Cached8101.Cross.BlockBudget
open SixCore (core coreMem taggedInCore)
open Restricted (omissions)
attribute [local irreducible] core near vertices pureSigns omissions
set_option maxHeartbeats 1700000

theorem strictInactiveAcross {K:Candidate} {f c} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    {S} (tight:Matching.TightSet K (paired f).card S)
    (large:(mixed K f c).card<(cleanCore K f c).card) (cover:cleanCore K f c⊆(activeMix K f c).biUnion (omissions K c)):
    (activeMix K f (!c)).card<(mixed K f c).card:=by
  classical
  by_contra! many
  have sub:activeMix K f (!c)⊆mixed K f c:=by rw [←mixed_swap K f c];exact Finset.filter_subset _ _
  have eq:=Finset.eq_of_subset_of_card_le sub many
  have lim (s) (sm:s∈activeMix K f c):(omissions K c s).card≤1:=by
    have ms:=(Finset.mem_filter.mp sm).1
    have other:s∈activeMix K f (!c):=by rw [eq];exact ms
    exact mixedOtherCap K ho pref tight ms (Finset.mem_filter.mp other).2
  have cost:=(Finset.card_le_card cover).trans Finset.card_biUnion_le
  have sm:=Finset.sum_le_sum lim
  rw [Finset.sum_const,smul_eq_mul,Nat.mul_one] at sm
  have lo:=Finset.card_le_card (show activeMix K f c⊆mixed K f c from Finset.filter_subset _ _)
  omega

theorem lowerClean {K:Candidate} {f c D k a b p q m S} (V:State K f S c k a b p q m D):
    a≤(cleanCore K f c).card+D.y+D.w ∧ k≤(cleanTags K f c).card+D.y:=by
  have hit:=missedCost (core K.A K.B c) (fringe K f (!c))
  have sub:=splitShore (taggedInCore V.owns V.prefers c) (fringe K f (!c))
  change (actual K f c).w+(actual K f c).y=_ at sub
  have tag:=missedCost (tagged f c) (fringe K f (!c))
  change (tagged f c).card≤(cleanTags K f c).card+(actual K f c).y at tag
  change (core K.A K.B c).card≤(cleanCore K f c).card+_ at hit
  rw [V.leftSize] at hit
  rw [V.allocation] at sub tag
  rw [taggedCount V.owns,V.shared] at tag
  exact ⟨by omega,tag⟩

theorem uniqueSquare {K f S c D b m k} (C:State K f S c k 10 10 1 b m D)
    (cost:edges (core K.A K.B c) (core K.A K.B (!c))=15) (big:5≤k)
    (few:(activeMix K f c).card≤1) (out:¬TripleBand (10-k) D) : k≤2+D.y:=by
  obtain ⟨R⟩:=getProfile K C.owns C.prefers c
  have cv:=squareMixedOmissions R C.owns C.prefers C.pure (C.shared ▸ big) C.leftSize C.rightSize cost
  obtain ⟨P⟩:=clearCrown R C.owns C.prefers C.pure few cv
  have two:=noOutsideTriple C.owns C.prefers P Finset.sdiff_subset (Finset.Subset.refl _) C.leftSize C.rightSize cost (by rwa [C.allocation,C.shared]) (0,false)
  have sz:=P.groupSum
  rw [Finset.sum_singleton] at sz
  have h:=(lowerClean C).2
  omega

theorem oppIdle {K f S c D b m k} (C:State K f S c k 10 10 1 b m D)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15) (big:5≤k) (cost:m+D.y+D.w<10):
    (activeMix K f (!c)).card<m:=by
  obtain ⟨R⟩:=getProfile K C.owns C.prefers c
  have cv:=squareMixedOmissions R C.owns C.prefers C.pure (C.shared ▸ big) C.leftSize C.rightSize e
  have lc:=(lowerClean C).1
  have z:=strictInactiveAcross C.owns C.prefers C.tight (by rw [C.mixedSize];omega) cv
  rwa [C.mixedSize] at z

def Assigned.shrinkPalette {T M J H} (D:Cross.Assigned T M J)
    (take:∀p∈T,D.lab p∈H):Cross.Assigned T M H:=⟨D.C,D.clean,D.lab,take,D.mate,D.inj,D.onto,D.force⟩

theorem twiceMass {T M J} (D:Cross.Assigned T M J) (full:2*J.card≤D.C.card) (cap:∀s∈J,D.a s≤2):
    2*T.card≤edges T M+2*J.card:=by
  classical
  have eq (s) (sm:s∈J):D.a s=2:=by
    have a:=Finset.sum_le_sum (s:=J.erase s) (fun i im=>cap i (Finset.mem_erase.mp im).2)
    rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm] at a
    have e:=Finset.sum_erase_add J D.a sm
    rw [D.counts.2] at e
    have cnt:=Finset.card_erase_add_one sm
    have h:=cap s sm
    omega
  have le:=Finset.sum_le_sum (s:=J) (fun i im=>show 2*D.n i ≤ Cross.Assigned.mass (D.n i) (D.a i)+2 by rw [Cross.Assigned.mass,eq i im];omega)
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Nat.mul_comm _ 2,←Finset.mul_sum,D.counts.1,←D.massRow] at le
  have eb:=Finset.sum_le_sum D.rowMin
  change _≤edges M T at eb
  rw [symmetric M T] at eb
  omega

theorem pureSaturated {K f S c D k p q m} (C:State K f S c k 10 10 p q m D)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15) (empty:(activeMix K f c).card=0)
    (outside:¬TripleBand (10-k) D) (many:2*p+D.y≤k):2*k≤D.z+2*p:=by
  obtain ⟨R⟩:=getProfile K C.owns C.prefers c
  obtain ⟨F⟩:=blockedFreeRoute K C.owns C.prefers R
  let G:=freeAssigned F C.owns C.prefers
  have take (v) (vm:v∈tagged f c):G.lab v∈pureSigns K f c:=by
    by_contra no
    have mix:G.lab v∈mixed K f c:=Finset.mem_sdiff.mpr ⟨G.inside v vm,no⟩
    have am:G.lab v∈activeMix K f c:=Finset.mem_filter.mpr ⟨mix,
      Finset.card_pos.mpr ⟨v,Finset.mem_inter.mpr ⟨vm,F.holds v vm⟩⟩⟩
    have pos:=Finset.card_pos.mpr ⟨_,am⟩
    omega
  let W:=Assigned.shrinkPalette G take
  have a:∀s∈pureSigns K f c,W.a s≤2:=by
    intro s _
    exact noOutsideTriple C.owns C.prefers W.clearPacking W.clean (Finset.Subset.refl _) C.leftSize C.rightSize e (by rwa [C.allocation,C.shared]) s
  have ctag:=(lowerClean C).2
  have full:2*(pureSigns K f c).card≤W.C.card:=by
    change 2*(pureSigns K f c).card≤(cleanTags K f c).card
    rw [C.pure];omega
  have h:=twiceMass W full a
  rw [taggedCount C.owns,C.shared,C.pure] at h
  change 2*k≤(actual K f c).z+2*p at h
  rwa [C.allocation] at h

theorem noOneSix {K f S c D q m} (C:State K f S c 6 10 10 1 q m D)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15) (sort:1≤q) :False:=by
  have mem:=square15Coarse K C.owns C.prefers C.tight c C.leftSize C.rightSize e (by rwa [C.pure,C.otherPure])
  rw [C.shared,C.pure,C.otherPure,C.allocation] at mem
  have rev:edges (core K.A K.B (!c)) (core K.A K.B (!(!c)))=15:=by simpa only [Bool.not_not,symmetric (core K.A K.B (!c)) (core K.A K.B c)] using e
  have parts:=partsCount K C.owns c
  rw [C.shared,C.pure,C.otherPure,C.mixedSize] at parts
  by_cases same:q=1
  · subst q
    change D∈T1010K6P1Q1.leftOver at mem
    have check:=of_decide_eq_true (List.all_eq_true.mp (show T1010K6P1Q1.leftOver.all (fun t:Caps=>decide (2+t.x+t.w<10 ∧ 2+t.y+t.w<10 ∧ (t.x≤3 ∨ t.y≤3) ∧ ¬TripleBand 4 t))=true by decide +kernel) D mem)
    have flip:¬TripleBand 4 D.flip:=by intro h;apply check.2.2.2;exact ⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩
    have left:=oppIdle C.flip rev (by decide) (by change m+D.x+D.w<10;omega)
    have right:=oppIdle C e (by decide) (by omega)
    simp only [Bool.not_not] at left
    have la:=uniqueSquare C e (by decide) (by omega) check.2.2.2
    have lb:=uniqueSquare C.flip rev (by decide) (by omega) flip
    change 6≤2+D.x at lb
    rcases check.2.2.1 with h|h <;> omega
  by_cases two:q=2
  · subst q
    change D∈T1010K6P1Q2.leftOver at mem
    have ck:=of_decide_eq_true (List.all_eq_true.mp (show T1010K6P1Q2.leftOver.all (fun t:Caps=>decide (1+t.y+t.w<10 ∧ ¬TripleBand 4 t.flip ∧ 4+t.x≤6 ∧ t.z+4<12))=true by decide +kernel) D mem)
    have idle:=oppIdle C e (by decide) (by omega)
    have bad:=pureSaturated C.flip rev (by omega) ck.2.1 ck.2.2.1
    change 12≤D.z+4 at bad
    omega
  have em:twelveRest 6 1 q=[]:=by simp [twelveRest,same,two]
  exact List.not_mem_nil (em ▸ mem)
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.noOneSix

