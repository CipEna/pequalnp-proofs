import PEqualNP.Research.L_meta_8101.L_meta_8101_P19FringeFrames
namespace Cached8101.Cross.BlockBudget.Owner19
open SixCore (core coreMem taggedInCore)
open FreeRoute (G B g b)
open Reserve19 (patch)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

structure Site where
  l:Bool
  r:Bool
  x:Nat
  w:Nat
deriving DecidableEq,Repr
structure Three (α:Type) where
  a:α
  b:α
  c:α
deriving DecidableEq,Repr
def Three.at' {α} (X:Three α) (k:Fin 3):α:=![X.a,X.b,X.c] k
def Three.sum {α} (X:Three α) (g:α→Nat):Nat:=g X.a+g X.b+g X.c
def tripleOf {α} (s:Fin 3→α):Three α:=⟨s 0,s 1,s 2⟩
theorem tripleRead {α} (s:Fin 3→α) (k): (tripleOf s).at' k=s k:=by fin_cases k <;> rfl
theorem sumRead {α} (s:Fin 3→α) (k:α→Nat):(tripleOf s).sum k=∑i:Fin 3,k (s i):=by
  simp only [Fin.sum_univ_three,Three.sum,tripleOf,Nat.add_assoc]
def bitN (a:Bool):Nat:=if a then 1 else 0
def has (q:Site) (s:Bool):Bool:=if s then q.r else q.l
def clearBit (q:Site) (s:Bool):Bool:=has q s && decide (q.w=0)
def minusMass (q:Site) (s:Bool) (r:Item):Nat:=r.g+(r.b-bitN (clearBit q s))
def usable (q:Site) (s:Bool) (r:Item):Bool:=(has q s) && decide (r.t<2 ∨ minusMass q s r≤2)
def priceAt (W:Three Site) (q:Fin 3) (s:Bool) (r:Item):Nat:=
  let a:=W.at' q
  if usable a s r then
    let mass:=minusMass a s r
    let bound:=if 2≤mass then 1 else if 1≤mass then 5 else 6
    let rate:=fun j=>if j≠q ∧ clearBit (W.at' j) s then (W.at' j).x else 6
    min bound (min (rate 0) (min (rate 1) (rate 2)))
  else 0
def weights (E:Extras):Three Nat:=⟨E.u.h,E.v.h,E.w.h⟩
def ticks (flag:Bool) (n:Nat):Nat:=if flag then n else 0
def demands (q:Site) (r s:Item):Prop:=
  (q.l || q.r)=true ∧ q.x+q.w≤5 ∧ ticks q.l r.n+ticks q.r s.n≤q.x ∧
    ticks (clearBit q false) r.t+ticks (clearBit q true) s.t≤q.x ∧
    (usable q false r || usable q true s)=true
instance (q r s):Decidable (demands q r s):=by unfold demands;infer_instance
def registered (W:Three Site) (D:Caps) (r s:Item):Prop:=
  W.sum Site.x=D.x ∧ W.sum Site.w=D.w ∧
  W.sum (fun q=>bitN q.l)=r.v ∧ W.sum (fun q=>bitN q.r)=s.v ∧
  W.sum (fun q=>bitN (clearBit q false))=r.b ∧ W.sum (fun q=>bitN (clearBit q true))=s.b ∧
  ∀i:Fin 3,demands (W.at' i) r s
instance (W D r s):Decidable (registered W D r s):=by unfold registered;infer_instance
def localBounds (W:Three Site) (r s:Item) (H:Three Nat):Prop:=
  ∀q:Fin 3,H.at' q≤priceAt W q false r+priceAt W q true s
instance (W r s H):Decidable (localBounds W r s H):=by unfold localBounds;infer_instance
def totals (W:Three Site) (H:Three Nat) (f:Site→Nat→Nat):Nat:=f W.a H.a+f W.b H.b+f W.c H.c
def tagFee (q:Site) (h:Nat):Nat:=h*min q.x (6-h)
def fringeFee (q:Site) (h:Nat):Nat:=h*q.w
def prices (W:Three Site) (H:Three Nat) (D:Caps) (u v:Item):Prop:=
  30≤D.z+u.h*(6-u.h)+v.h*(6-v.h)+totals W H tagFee ∧
  18≤D.x+u.h*(3-u.v)+v.h*(3-v.v)+totals W H fringeFee
instance (W H D u v):Decidable (prices W H D u v):=by unfold prices;infer_instance

noncomputable def siteOf {K f c} (P:Routes K f c) (q:V):Site:=
  ⟨decide (q∈vertices K.A K.B P.i),decide (q∈vertices K.A K.B P.j),
   degree (tagged f (!c)) q,degree (fringe K f (!c)) q⟩
noncomputable def panel {K f c U} (P:Routes K f c) (J:Frame U):Three Site:=
  tripleOf (fun k=>siteOf P (J.p k))
def signAt {K f c} (P:Routes K f c) (s:Bool):OperandId 20:=if s then P.j else P.i
theorem hasEq {K f c} (P:Routes K f c) (q:V) (s:Bool):
    has (siteOf P q) s=decide (q∈vertices K.A K.B (signAt P s)):=by cases s <;> rfl
theorem noNear {A:Finset V} {q:V}: q∉A.biUnion near ↔ degree A q=0:=by
  classical
  rw [degree,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h u m;obtain ⟨ua,adj⟩:=Finset.mem_filter.mp m
    exact h (Finset.mem_biUnion.mpr ⟨u,ua,near_mem.mpr (near_mem.mp adj).symm⟩)
  · intro h m;obtain ⟨u,ua,adj⟩:=Finset.mem_biUnion.mp m
    exact h u (Finset.mem_filter.mpr ⟨ua,near_mem.mpr (near_mem.mp adj).symm⟩)
theorem clearEq {K f c} (P:Routes K f c) {q} (qu:q∈fringe K f c) (s:Bool):
    clearBit (siteOf P q) s=decide (q∈B K f c (signAt P s)):=by
  apply Bool.eq_iff_iff.mpr
  simp only [clearBit,Bool.and_eq_true,hasEq,decide_eq_true_eq]
  change _ ∧ degree (fringe K f (!c)) q=0 ↔ _
  rw [←noNear];change _ ↔ q∈(fringe K f c∩vertices K.A K.B (signAt P s))\_
  simp [qu]

theorem patchSize {K f c s p} (pu:p∈fringe K f c):
    (patch K f c s p).card=g K f c s+(b K f c s-bitN (decide (p∈B K f c s))):=by
  classical
  have diff:Disjoint (G K f c s) (B K f c s):=Finset.disjoint_left.mpr (by
    intro q qg qb;exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp qb).1).1).2 (FreeRoute.taggedClearMem qg))
  have out:p∉G K f c s:=fun h=>(Finset.mem_sdiff.mp pu).2 (FreeRoute.taggedClearMem h)
  have eq:patch K f c s p=G K f c s ∪ (B K f c s).erase p:=by
    ext q;simp only [patch,Finset.mem_union,Finset.mem_erase];constructor
    · rintro ⟨ne,g|b⟩;exact Or.inl g;exact Or.inr ⟨ne,b⟩
    · rintro (g|⟨ne,b⟩);exact ⟨fun eq=>out (eq ▸ g),Or.inl g⟩;exact ⟨ne,Or.inr b⟩
  rw [eq,Finset.card_union_of_disjoint (diff.mono_right (Finset.erase_subset ..))]
  by_cases pb:p∈B K f c s
  · have size:=Finset.card_erase_add_one pb
    simp only [bitN,decide_eq_true pb,ite_true];change (G K f c s).card+((B K f c s).erase p).card=(G K f c s).card+((B K f c s).card-1);omega
  · simp [Finset.erase_eq_of_notMem pb,pb,bitN,FreeRoute.g,FreeRoute.b]

theorem massEq {K f c} (P:Routes K f c) {q} (qu:q∈fringe K f c) (s:Bool):
    minusMass (siteOf P q) s (pureItem P.R P.F (signAt P s))=(patch K f c (signAt P s) q).card:=by
  rw [patchSize qu,minusMass,clearEq P qu];rfl
theorem usableEq {K f c} (P:Routes K f c) {q} (qu:q∈fringe K f c) (s:Bool):
    usable (siteOf P q) s (pureItem P.R P.F (signAt P s))=true ↔
    q∈vertices K.A K.B (signAt P s) ∧ (P.F.t (signAt P s)<2 ∨ (patch K f c (signAt P s) q).card≤2):=by
  simp only [usable,Bool.and_eq_true,hasEq,decide_eq_true_eq,massEq P qu];rfl
end Cached8101.Cross.BlockBudget.Owner19
#print axioms Cached8101.Cross.BlockBudget.Owner19.patchSize
