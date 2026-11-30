import PEqualNP.Research.L_meta_8101.L_meta_8101_P12MainAllocation
import PEqualNP.Research.L_meta_8101.L_meta_8101_P13Covers0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P13Covers1
namespace Cached8101.Cross.BlockBudget
open SixCore (core)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1500000
theorem noEightState {K f S c D} (C:State K f S c 8 10 10 2 2 2 D)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15) :False:=by
  have table {d U} (V:State K f S d 8 10 10 2 2 2 U) (e':edges (core K.A K.B d) (core K.A K.B (!d))=15):U∈T1010K8P2Q2.leftOver:=by
    have h:=square15Coarse K V.owns V.prefers V.tight d V.leftSize V.rightSize e' (by rw [V.pure,V.otherPure])
    rw [V.shared,V.pure,V.otherPure,V.allocation] at h
    exact h
  have reverse:edges (core K.A K.B (!c)) (core K.A K.B (!(!c)))=15:=by simpa only [Bool.not_not,symmetric (core K.A K.B (!c)) (core K.A K.B c)] using e
  have mem:=table C e
  have opp:=table C.flip reverse
  by_cases one:(activeMix K f c).card≤1
  · exact noLowEight C e mem one
  by_cases two:(activeMix K f (!c)).card≤1
  · exact noLowEight C.flip reverse opp two
  have a:=((actualModesTwo K C.owns C.prefers C.tight c C.mixedSize).resolve_left one).resolve_left two
  have b:=((actualModesTwo K C.owns C.prefers C.tight (!c) C.flip.mixedSize).resolve_left two).resolve_left (by simpa only [Bool.not_not] using one)
  rcases p13Coverage1 D mem with h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact box1cut0 C e h a
  · exact box1cut0 C.flip reverse h b
  · exact box1cut1 C e h a
  · exact box1cut1 C.flip reverse h b
  · exact box1cut2 C e h a
  · exact box1cut2 C.flip reverse h b
  · exact box1cut3 C e h a
  · exact box1cut3 C.flip reverse h b
  · exact box1cut4 C e h a
  · exact box1cut4 C.flip reverse h b
  · exact box1cut5 C e h a
  · exact box1cut5 C.flip reverse h b
  · subst D;exact noSecondTwo C e
theorem eightSquareClosed (K:Candidate) {f S} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (c:Bool) (k:(paired f).card=8)
    (a:(core K.A K.B c).card=10) (b:(core K.A K.B (!c)).card=10)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15) :False:=by
  have sorted {d} (a':(core K.A K.B d).card=10) (b':(core K.A K.B (!d)).card=10)
      (ed:edges (core K.A K.B d) (core K.A K.B (!d))=15) (ord:(pureSigns K f d).card≤(pureSigns K f (!d)).card):False:=by
    obtain ⟨p,q,_⟩:=squareEightSorted K ho pref tight d k a' b' ed ord
    have parts:=partsCount K ho d
    obtain ⟨col,row⟩:=square15Degrees K d a' b' ed
    exact noEightState (D:=actual K f d) ⟨ho,pref,tight,k,a',b',p,q,by omega,rfl,fun i im=>(col i im).trans (by decide),fun i im=>(row i im).trans (by decide)⟩ ed
  rcases le_total (pureSigns K f c).card (pureSigns K f (!c)).card with l|l
  · exact sorted a b e l
  · exact sorted b (by simpa only [Bool.not_not] using a) (by simpa only [Bool.not_not,symmetric (core K.A K.B (!c)) (core K.A K.B c)] using e) (by simpa only [Bool.not_not] using l)

end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.eightSquareClosed
