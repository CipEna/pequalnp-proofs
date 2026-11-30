import PEqualNP.Research.L_meta_8101.L_meta_8101_P11RowPool
namespace Cached8101.Cross.BlockBudget
set_option maxHeartbeats 650000
def between (lo hi : Nat) : List Nat:=List.range' lo (hi+1-lo)
theorem inBetween {lo hi v : Nat} (l : lo≤v) (u : v≤hi) : v∈between lo hi:=by
  unfold between; apply List.mem_range'.mpr
  exact ⟨v-lo,by omega,by omega⟩
def partners (a k : Nat) (D : Caps) (r : Item) (t : Nat) : List Item :=
  (between (max t (k-r.h)) k).flatMap fun h =>
    (between (a-k-r.v) (a-k)).flatMap fun v =>
      (List.range (min 3 h+1)).flatMap fun n =>
        if primary D 4 n h v ∧ r.n+n≤k ∧ en r.n r.h+en n h≤D.z ∧ r.n*r.v+n*v≤D.x then
          (between (k-(r.g+D.y)) h).flatMap fun g =>
            ((between (a-k-(r.b+D.w)) v).filter fun b =>
              decide (clear D 4 4 h v t g b ∧ ce r.t r.g+ce t g≤D.z ∧ r.t*r.b+t*b≤D.x)).map
                fun b => (⟨n,h,v,t,g,b⟩ : Item)
        else []
theorem inPartners {bank a k j mode D r s l} (good : Valid k (a-k) D s) (fit : Fits bank a k j mode D r s l) :
    s∈partners a k D r s.t:=by
  obtain ⟨_,nn,hh,vv,gg,bb,ee,ff,cc,xx,_⟩:=fit
  obtain ⟨hk,vu,n3,th,gh,bv,pr,cl⟩:=good
  unfold partners
  refine List.mem_flatMap.mpr ⟨s.h,inBetween (max_le th (by omega)) hk,?_⟩
  refine List.mem_flatMap.mpr ⟨s.v,inBetween (by omega) vu,?_⟩
  refine List.mem_flatMap.mpr ⟨s.n,List.mem_range.mpr (Nat.lt_succ_of_le (le_min n3 pr.1.1)),?_⟩
  rw [ite_eq_left (show primary D 4 s.n s.h s.v ∧ r.n+s.n≤k ∧ en r.n r.h+en s.n s.h≤D.z ∧ r.n*r.v+s.n*s.v≤D.x from ⟨pr,by omega,by omega,ff⟩)]
  refine List.mem_flatMap.mpr ⟨s.g,inBetween (by omega) gh,?_⟩
  exact List.mem_map.mpr ⟨s.b,List.mem_filter.mpr ⟨inBetween (by omega) bv,decide_eq_true ⟨cl,by omega,xx⟩⟩,rfl⟩

def screened (bank : Bank) (a k j p mode : Nat) (D : Caps) (tr ts : Nat) : Bool :=
  let tl:=k-tr-ts
  if mode=0 ∧ 0<tl ∨ p≤1 ∧ 0<ts then true else
    (pool k (a-k) D tr).all fun r =>
      (partners a k D r ts).all fun s =>
        if p≤1 ∧ s≠zero then true else
          (slots (decide (0<mode)) k 0 D tl).all fun l => !(decide (Fits bank a k j mode D r s l))
def Cleared (bank : Bank) (a k j p mode : Nat) (D : Caps) : Prop :=
  ∀tr : Fin (k+1),∀ts : Fin (k-tr.val+1),screened bank a k j p mode D tr ts=true
instance (bank a k j p mode D) : Decidable (Cleared bank a k j p mode D):=by unfold Cleared; infer_instance
theorem exclude {bank a k j p mode D} (checked : Cleared bank a k j p mode D) : ¬SmallProfile bank a k j p mode D:=by
  rintro ⟨r,s,l,rg,sg,pad,lg,empty,fit⟩
  have tot:=fit.1
  have eq : k-r.t-s.t=l.t:=by omega
  have hz : mode=0 → l.t=0:=fun z => congrArg Item.t (empty z)
  have sz : p≤1 → s.t=0:=fun z => congrArg Item.t (pad z)
  have no : ¬(mode=0 ∧ 0<l.t ∨ p≤1 ∧ 0<s.t):=by omega
  have check:=checked ⟨r.t,by omega⟩ ⟨s.t,by change s.t<k-r.t+1; omega⟩
  change screened bank a k j p mode D r.t s.t=true at check
  simp only [screened,eq,ite_eq_right no,List.all_eq_true] at check
  have on:=check r (inPool rg) s (inPartners sg fit)
  rw [ite_eq_right (show ¬(p≤1 ∧ s≠zero) from fun ⟨h,n⟩ => n (pad h))] at on
  have lmem:=inSlots (flag:=decide (0<mode)) lg (fun n => empty (by simpa using n))
  have bad:=(List.all_eq_true.mp on) l lmem
  simp [fit] at bad
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.exclude
