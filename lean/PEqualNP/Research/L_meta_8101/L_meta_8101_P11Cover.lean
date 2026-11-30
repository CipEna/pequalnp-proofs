import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Pair
namespace Cached8101.Cross.BlockBudget
open SixCore (core)
attribute [local irreducible] core vertices near pureSigns
set_option maxHeartbeats 750000
def Cover (ls : List Cert) (rest : List Caps) (k a b p q m d r e : Nat) : Prop :=
  ∀z : Fin (e+1),∀x : Fin (e-z.val+1),∀y : Fin (e-z.val-x.val+1),
    let w:=e-z.val-x.val-y.val
    let D : Caps:=⟨z,x,y,w⟩
    D.y+D.w≤d*(b-k) → D.x+D.w≤r*(a-k) →
    D∈rest ∨ (ls.any fun C => decide (Cuts C k a b p q m D))=true
instance (ls rest k a b p q m d r e) : Decidable (Cover ls rest k a b p q m d r e):=by
  unfold Cover; infer_instance
def Table (rest : List Caps) (k a b p q m d r e : Nat) : Prop :=
  ∃ ls : List Cert, (∀C∈ls,Checked C k a b d r) ∧ Cover ls rest k a b p q m d r e
theorem applyTable (K : Candidate) {f : V→OperandId 20} (ho : ∀p,Owns K.A K.B p (f p)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (c) {rest k a b p q m d r e}
    (tab : Table rest k a b p q m d r e)
    (hk : (paired f).card=k) (ha : (core K.A K.B c).card=a) (hb : (core K.A K.B (!c)).card=b)
    (hp : (pureSigns K f c).card=p) (hq : (pureSigns K f (!c)).card=q) (hm : (mixed K f c).card=m)
    (cap : ∀v∈core K.A K.B (!c),degree (core K.A K.B c) v≤d)
    (row : ∀v∈core K.A K.B c,degree (core K.A K.B (!c)) v≤r) (he : edges (core K.A K.B c) (core K.A K.B (!c))=e) :
    actual K f c∈rest := by
  obtain ⟨ls,checked,cover⟩:=tab
  obtain ⟨sz,lu,lv⟩:=shape K ho pref c cap row
  rw [he] at sz; rw [hb,hk] at lu; rw [ha,hk] at lv
  let D:=actual K f c
  change D.z+D.x+D.y+D.w=e at sz
  have eq : (⟨D.z,D.x,D.y,e-D.z-D.x-D.y⟩ : Caps)=D:=by
    have last : e-D.z-D.x-D.y=D.w:=by omega
    rw [last]
  have pass:=cover ⟨D.z,by omega⟩ ⟨D.x,by change D.x<e-D.z+1; omega⟩ ⟨D.y,by change D.y<e-D.z-D.x+1; omega⟩
  dsimp only at pass
  have last : e-D.z-D.x-D.y=D.w:=by omega
  rw [last] at pass
  rcases pass lu lv with keep|win
  · exact keep
  · obtain ⟨C,cm,cuts⟩:=List.any_eq_true.mp win
    have ok:=checked C cm
    rw [←hk,←ha,←hb] at ok
    have excl:=sound K ho pref tight c C cap row ok
    rw [hk,ha,hb,hp,hq,hm] at excl
    exact False.elim (excl (of_decide_eq_true cuts))
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.applyTable
