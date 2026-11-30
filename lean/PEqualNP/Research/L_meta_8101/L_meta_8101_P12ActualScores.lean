import PEqualNP.Research.L_meta_8101.L_meta_8101_P12Ledger
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Pair
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] near vertices core pureSigns
set_option maxHeartbeats 750000
theorem mateCovers {K : Candidate} {f c} (R : ProfileRoute K f c)
    (ho : ∀p,Owns K.A K.B p (f p)) :
    (tagged f c).image R.toPacking.mate=tagged f (!c):=by
  apply Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr R.toPacking.mates)
  rw [Finset.card_image_of_injOn R.toPacking.unique,taggedCount ho c,taggedCount ho (!c)]
noncomputable def freeAssigned {K : Candidate} {f c} {R : ProfileRoute K f c} (F : FreeRoute K f c R)
    (ho : ∀p,Owns K.A K.B p (f p)) (pref : PrefersSingles K.A K.B f) :
    Assigned (tagged f c) (tagged f (!c)) (freeFor K f c) where
  C:=clearOf (tagged f c) (fringe K f (!c))
  clean:=Finset.sdiff_subset
  lab:=F.label
  inside:=F.labels
  mate:=R.toPacking.mate
  inj:=R.toPacking.unique
  onto:=mateCovers R ho
  force:=by
    intro q qm p pt eq ne
    have qs : q∈clearOf (core K.A K.B c) (fringe K f (!c)):=FreeRoute.clearSub (taggedInCore ho pref c) qm
    exact F.clear p pt q qs (by change q∈vertices K.A K.B (F.label p); rw [←eq]; exact F.holds q (Finset.mem_sdiff.mp qm).1) ne

theorem freeNoClash (K : Candidate) {f} (ho : ∀p,Owns K.A K.B p (f p)) (pref : PrefersSingles K.A K.B f)
    (c : Bool) (h d b : Nat) (forward:edges (tagged f c) (fringe K f (!c))≤d)
    (reverse:edges (tagged f (!c)) (fringe K f c)≤b) :
    ¬Assigned.Clash h (freeFor K f c).card (freeFor K f (!c)).card (paired f).card d b
      (edges (tagged f c) (tagged f (!c))):=by
  obtain ⟨R⟩:=getProfile K ho pref c; obtain ⟨F⟩:=blockedFreeRoute K ho pref R
  obtain ⟨G⟩:=getProfile K ho pref (!c); obtain ⟨U⟩:=blockedFreeRoute K ho pref G
  let D:=freeAssigned F ho pref; let E:=freeAssigned U ho pref
  have h0 : (tagged f c).card≤D.C.card+d:=(missedCost (tagged f c) (fringe K f (!c))).trans (Nat.add_le_add_left forward _)
  have h1 : (tagged f (!c)).card≤E.C.card+b:=by
    change _≤(clearOf (tagged f (!c)) (fringe K f (!(!c)))).card+b
    simp only [Bool.not_not]; exact (missedCost (tagged f (!c)) (fringe K f c)).trans (Nat.add_le_add_left reverse _)
  obtain ⟨l,lm,ls⟩:=D.observed h d h0
  obtain ⟨r,rm,rs⟩:=E.observed h b h1
  simp only [Bool.not_not] at rs
  rw [symmetric (tagged f (!c)) (tagged f c)] at rs
  rw [taggedCount ho c] at lm
  rw [taggedCount ho (!c)] at rm
  exact Assigned.pairedFits lm ls rm rs
end Cached8101.Cross
#print axioms Cached8101.Cross.freeNoClash
