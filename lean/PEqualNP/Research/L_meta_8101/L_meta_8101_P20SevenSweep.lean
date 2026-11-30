import PEqualNP.Research.L_meta_8101.L_meta_8101_P20SevenPhysical
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20Proof7Z8X4X4X0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20Proof7Z9X2X2X3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20Proof7Z9X3X2X2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20Proof7Z9X4X2X1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20Proof7Z9X3X3X1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20Proof7Z9X4X3X0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20Proof7Z10X2X2X2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20Proof7Z10X2X3X1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20Proof7Z10X3X2X1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20Proof7Z10X4X2X0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20Proof7Z10X3X3X0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20Proof7Z11X1X1X3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20Proof7Z11X2X1X2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20Proof7Z11X3X1X1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20Proof7Z11X2X2X1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20Proof7Z11X2X3X0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20Proof7Z12X1X1X2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20Proof7Z12X1X2X1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20Proof7Z12X2X1X1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20Proof7Z12X1X3X0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20Proof7Z12X2X2X0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20Proof7Z13X1X1X1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20Proof7Z15X0X0X1
namespace Cached8101.Cross.BlockBudget.Owners20.Seven.SevenSweep
open SixCore (core)
attribute [local irreducible] core pureSigns actual mixed paired
set_option maxHeartbeats 1800000
def covered : List Caps:=[⟨8,4,4,0⟩,⟨9,2,2,3⟩,⟨9,2,3,2⟩,⟨9,2,4,1⟩,⟨9,3,2,2⟩,⟨9,3,3,1⟩,⟨9,3,4,0⟩,⟨9,4,2,1⟩,⟨9,4,3,0⟩,⟨10,2,2,2⟩,⟨10,2,3,1⟩,⟨10,2,4,0⟩,⟨10,3,2,1⟩,⟨10,3,3,0⟩,⟨10,4,2,0⟩,⟨11,1,1,3⟩,⟨11,1,2,2⟩,⟨11,1,3,1⟩,⟨11,2,1,2⟩,⟨11,2,2,1⟩,⟨11,2,3,0⟩,⟨11,3,1,1⟩,⟨11,3,2,0⟩,⟨12,1,1,2⟩,⟨12,1,2,1⟩,⟨12,1,3,0⟩,⟨12,2,1,1⟩,⟨12,2,2,0⟩,⟨12,3,1,0⟩,⟨13,1,1,1⟩,⟨15,0,0,1⟩]
theorem exclude {K f S c} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S)
    (k:(paired f).card=7) (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=9)
    (p:(pureSigns K f c).card=2) (q:(pureSigns K f (!c)).card=2)
    (tp:countTypes K f c=⟨0,0,1⟩) (ds:actual K f c∈covered):False:=by
  classical
  have count:=partsCount K ho c
  obtain ⟨m,one⟩:=Finset.card_eq_one.mp (show (mixed K f c).card=1 by omega)
  have tm:=congrArg TypeCount.b tp
  change (∑s∈mixed K f c,pairTag (ProfileRoute.h K f c s) (ProfileRoute.h K f (!c) s))=1 at tm
  rw [one,Finset.sum_singleton] at tm
  have use:0<ProfileRoute.h K f c m ∧ 0<ProfileRoute.h K f (!c) m:=by
    by_cases x:ProfileRoute.h K f c m=0
    · by_cases y:ProfileRoute.h K f (!c) m=0 <;> simp [pairTag,x,y] at tm
    by_cases y:ProfileRoute.h K f (!c) m=0
    · simp [pairTag,y] at tm
    exact ⟨Nat.pos_of_ne_zero x,Nat.pos_of_ne_zero y⟩
  have thin:=modeBounds K ho pref tight c;rw [tp] at thin
  obtain ⟨L⟩:=input ho pref k a b p one use.1 thin.1
  obtain ⟨R⟩:=input (c:=!c) ho pref k b (by simpa only [Bool.not_not] using a) q ((mixed_swap K f c).trans one) use.2 thin.2
  simp only [Bool.not_not] at R
  rw [actualFlip] at R
  simp only [covered,List.mem_cons,List.not_mem_nil,or_false] at ds
  rcases ds with d|d|d|d|d|d|d|d|d|d|d|d|d|d|d|d|d|d|d|d|d|d|d|d|d|d|d|d|d|d|d
  · rw [d] at L R
    obtain ⟨_,bad,_⟩:=lookup P20Proof7Z8X4X4X0.certificate L;exact List.not_mem_nil bad
  · rw [d] at L R
    obtain ⟨_,bad,_⟩:=lookup P20Proof7Z9X2X2X3.certificate L;exact List.not_mem_nil bad
  · rw [d] at L R
    obtain ⟨_,bad,_⟩:=lookup P20Proof7Z9X3X2X2.certificate R;exact List.not_mem_nil bad
  · rw [d] at L R
    obtain ⟨_,bad,_⟩:=lookup P20Proof7Z9X4X2X1.certificate R;exact List.not_mem_nil bad
  · rw [d] at L R
    obtain ⟨_,bad,_⟩:=lookup P20Proof7Z9X3X2X2.certificate L;exact List.not_mem_nil bad
  · rw [d] at L R
    exact reject (lookup P20Proof7Z9X3X3X1.certificate L) (lookup P20Proof7Z9X3X3X1.certificate R) (by decide +kernel)
  · rw [d] at L R
    obtain ⟨_,bad,_⟩:=lookup P20Proof7Z9X4X3X0.certificate R;exact List.not_mem_nil bad
  · rw [d] at L R
    obtain ⟨_,bad,_⟩:=lookup P20Proof7Z9X4X2X1.certificate L;exact List.not_mem_nil bad
  · rw [d] at L R
    obtain ⟨_,bad,_⟩:=lookup P20Proof7Z9X4X3X0.certificate L;exact List.not_mem_nil bad
  · rw [d] at L R
    exact reject (lookup P20Proof7Z10X2X2X2.certificate L) (lookup P20Proof7Z10X2X2X2.certificate R) (by decide +kernel)
  · rw [d] at L R
    exact reject (lookup P20Proof7Z10X2X3X1.certificate L) (lookup P20Proof7Z10X3X2X1.certificate R) (by decide +kernel)
  · rw [d] at L R
    obtain ⟨_,bad,_⟩:=lookup P20Proof7Z10X4X2X0.certificate R;exact List.not_mem_nil bad
  · rw [d] at L R
    exact reject (lookup P20Proof7Z10X3X2X1.certificate L) (lookup P20Proof7Z10X2X3X1.certificate R) (by decide +kernel)
  · rw [d] at L R
    obtain ⟨_,bad,_⟩:=lookup P20Proof7Z10X3X3X0.certificate L;exact List.not_mem_nil bad
  · rw [d] at L R
    obtain ⟨_,bad,_⟩:=lookup P20Proof7Z10X4X2X0.certificate L;exact List.not_mem_nil bad
  · rw [d] at L R
    obtain ⟨_,bad,_⟩:=lookup P20Proof7Z11X1X1X3.certificate L;exact List.not_mem_nil bad
  · rw [d] at L R
    obtain ⟨_,bad,_⟩:=lookup P20Proof7Z11X2X1X2.certificate R;exact List.not_mem_nil bad
  · rw [d] at L R
    obtain ⟨_,bad,_⟩:=lookup P20Proof7Z11X3X1X1.certificate R;exact List.not_mem_nil bad
  · rw [d] at L R
    obtain ⟨_,bad,_⟩:=lookup P20Proof7Z11X2X1X2.certificate L;exact List.not_mem_nil bad
  · rw [d] at L R
    exact reject (lookup P20Proof7Z11X2X2X1.certificate L) (lookup P20Proof7Z11X2X2X1.certificate R) (by decide +kernel)
  · rw [d] at L R
    obtain ⟨_,bad,_⟩:=lookup P20Proof7Z11X2X3X0.certificate L;exact List.not_mem_nil bad
  · rw [d] at L R
    obtain ⟨_,bad,_⟩:=lookup P20Proof7Z11X3X1X1.certificate L;exact List.not_mem_nil bad
  · rw [d] at L R
    obtain ⟨_,bad,_⟩:=lookup P20Proof7Z11X2X3X0.certificate R;exact List.not_mem_nil bad
  · rw [d] at L R
    exact reject (lookup P20Proof7Z12X1X1X2.certificate L) (lookup P20Proof7Z12X1X1X2.certificate R) (by decide +kernel)
  · rw [d] at L R
    exact reject (lookup P20Proof7Z12X1X2X1.certificate L) (lookup P20Proof7Z12X2X1X1.certificate R) (by decide +kernel)
  · rw [d] at L R
    obtain ⟨_,bad,_⟩:=lookup P20Proof7Z12X1X3X0.certificate L;exact List.not_mem_nil bad
  · rw [d] at L R
    exact reject (lookup P20Proof7Z12X2X1X1.certificate L) (lookup P20Proof7Z12X1X2X1.certificate R) (by decide +kernel)
  · rw [d] at L R
    obtain ⟨_,bad,_⟩:=lookup P20Proof7Z12X2X2X0.certificate L;exact List.not_mem_nil bad
  · rw [d] at L R
    obtain ⟨_,bad,_⟩:=lookup P20Proof7Z12X1X3X0.certificate R;exact List.not_mem_nil bad
  · rw [d] at L R
    exact reject (lookup P20Proof7Z13X1X1X1.certificate L) (lookup P20Proof7Z13X1X1X1.certificate R) (by decide +kernel)
  · rw [d] at L R
    obtain ⟨_,bad,_⟩:=lookup P20Proof7Z15X0X0X1.certificate L;exact List.not_mem_nil bad
end Cached8101.Cross.BlockBudget.Owners20.Seven.SevenSweep
#print axioms Cached8101.Cross.BlockBudget.Owners20.Seven.SevenSweep.exclude
