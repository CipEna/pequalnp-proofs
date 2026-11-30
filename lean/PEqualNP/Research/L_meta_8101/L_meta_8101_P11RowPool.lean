import PEqualNP.Research.L_meta_8101.L_meta_8101_P11SmallRows
namespace Cached8101.Cross.BlockBudget
set_option maxHeartbeats 750000
/-- Enumerate only the requested number of blocked routes, so a later sum
fixes the last sign's route count before we inspect its holder counts. -/
def pool (k u : Nat) (D : Caps) (t : Nat) : List Item :=
  (List.range (k+1)).flatMap fun h =>
    if t≤h then (List.range (min 3 h+1)).flatMap fun n =>
      (List.range (u+1)).flatMap fun v =>
        if primary D 4 n h v then (List.range (h+1)).flatMap fun g =>
          ((List.range (v+1)).filter fun b => decide (clear D 4 4 h v t g b)).map fun b =>
            (⟨n,h,v,t,g,b⟩ : Item)
        else []
    else []
theorem inPool {k u D r} (good : Valid k u D r) : r∈pool k u D r.t:=by
  obtain ⟨hk,vu,n3,th,gh,bv,pr,cl⟩:=good
  unfold pool; apply List.mem_flatMap.mpr
  refine ⟨r.h,List.mem_range.mpr (Nat.lt_succ_of_le hk),?_⟩
  rw [if_pos th]; apply List.mem_flatMap.mpr
  refine ⟨r.n,List.mem_range.mpr (Nat.lt_succ_of_le (le_min n3 pr.1.1)),?_⟩
  apply List.mem_flatMap.mpr; refine ⟨r.v,List.mem_range.mpr (Nat.lt_succ_of_le vu),?_⟩
  rw [if_pos pr]; apply List.mem_flatMap.mpr; refine ⟨r.g,List.mem_range.mpr (Nat.lt_succ_of_le gh),?_⟩
  apply List.mem_map.mpr; exact ⟨r.b,List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le bv),decide_eq_true cl⟩,rfl⟩

def slots (used : Bool) (k u : Nat) (D : Caps) (t : Nat) : List Item :=
  if used then pool k u D t else if t=0 then [zero] else []
theorem inSlots {flag k u D r} (good : Valid k u D r) (pad : flag=false → r=zero) : r∈slots flag k u D r.t:=by
  cases flag
  · have eq:=pad rfl; subst r; simp [slots,zero]
  · exact inPool good

def passes (bank : Bank) (a k j p mode : Nat) (D : Caps) (tl tr : Nat) : Bool :=
  let ts:=k-tl-tr
  (slots (decide (0<mode)) k 0 D tl).all fun l =>
    (pool k (a-k) D tr).all fun r =>
      (slots (decide (1<p)) k (a-k) D ts).all fun s => !(decide (Fits bank a k j mode D r s l))
def AllPass (bank : Bank) (a k j p mode : Nat) (D : Caps) : Prop :=
  ∀tl : Fin (k+1),∀tr : Fin (k-tl.val+1),passes bank a k j p mode D tl tr=true
instance (bank a k j p mode D) : Decidable (AllPass bank a k j p mode D):=by unfold AllPass; infer_instance
theorem noProfile {bank a k j p mode D} (checked : AllPass bank a k j p mode D) : ¬SmallProfile bank a k j p mode D:=by
  rintro ⟨r,s,l,rg,sg,pad,lg,empty,fit⟩
  have tot:=fit.1
  have eq : k-l.t-r.t=s.t:=by omega
  have check:=checked ⟨l.t,by omega⟩ ⟨r.t,by change r.t<k-l.t+1; omega⟩
  change passes bank a k j p mode D l.t r.t=true at check
  simp only [passes,eq,List.all_eq_true] at check
  have lmem:=inSlots (flag:=decide (0<mode)) lg (fun n => empty (by simpa using n))
  have smem:=inSlots (flag:=decide (1<p)) sg (fun n => pad (by simpa using n))
  have denied:=check l lmem r (inPool rg) s smem
  simp [fit] at denied
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.noProfile
