import PEqualNP.Research.L_meta_8101.L_meta_8101_P14ShapeCover
namespace Cached8101.Plane21
open Cross
attribute [local irreducible] near
set_option maxHeartbeats 1200000

/-- Isomorphism from the two selected physical cores onto one indexed
incidence graph; the maps do not send the primary matching to plane edges. -/
structure SquareIndex (A B:Finset V) (k:Fin 9) where
  point:Fin 10→V
  line:Fin 10→V
  pInj:Function.Injective point
  lInj:Function.Injective line
  points:Finset.univ.image point=A
  lines:Finset.univ.image line=B
  inc:∀i j,point i∈near (line j) ↔ squareAdj k i j=true

theorem getSquareIndex {c A B} (ap:A⊆sameColor c) (bp:B⊆sameColor (!c))
    (a:A.card=10) (b:B.card=10) (cost:edges A B=15):∃k,Nonempty (SquareIndex A B k):=by
  classical
  obtain ⟨r,iso,normalized⟩:=N10 (shoreSet c A) ((shoreCard ap).trans a)
  let p:=iso.pt ∘ dp c;let l:=iso.ln ∘ dl c
  have pi:Set.InjOn p ↑A:=fun x xm y ym h=>(backP c x (mem_sameColor.mp (ap xm))).symm.trans
    ((congrArg (P c) (iso.ip h)).trans (backP c y (mem_sameColor.mp (ap ym))))
  have li:Set.InjOn l ↑B:=fun x xm y ym h=>(backL c x (mem_sameColor.mp (bp xm))).symm.trans
    ((congrArg (L c) (iso.il h)).trans (backL c y (mem_sameColor.mp (bp ym))))
  have pa:A.image p=pts L10[r]:=by simpa only [shoreSet,Finset.image_image,Function.comp_def,p] using normalized
  have link {x y} (xm:x∈A) (ym:y∈B):inc (p x) (l y)=true ↔ x∈near y:=by
    change inc (iso.pt _) (iso.ln _)=true ↔ _
    rw [iso.keep,planeEncoding c,backP c x (mem_sameColor.mp (ap xm)),backL c y (mem_sameColor.mp (bp ym))]
  have degEq (y) (ym:y∈B):deg (A.image p) (l y)=degree A y:=by
    have eq:(A.image p).filter (fun z=>inc z (l y))=(A.filter (fun x=>x∈near y)).image p:=by
      ext z;constructor
      · intro zm;obtain ⟨zp,ed⟩:=Finset.mem_filter.mp zm
        obtain ⟨x,xm,rfl⟩:=Finset.mem_image.mp zp
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨xm,(link xm ym).mp ed⟩)
      · intro zm;obtain ⟨x,xm,rfl⟩:=Finset.mem_image.mp zm
        obtain ⟨xa,xn⟩:=Finset.mem_filter.mp xm
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ xa,(link xa ym).mpr xn⟩
    unfold deg degree;rw [eq,Finset.card_image_of_injOn (pi.mono (Finset.filter_subset _ _))]
  have sz:(B.image l).card=10:=(Finset.card_image_of_injOn li).trans b
  have total:mass (pts L10[r]) (B.image l)=15:=by
    unfold mass;rw [←pa,Finset.sum_image li,Finset.sum_congr rfl degEq];exact cost
  obtain ⟨mask,lb,k,v,w,vi,wi,vs,ws,ed⟩:=normalizedShape r sz total
  have lift {U:Finset V} {z:V→F} {d:Nat} {u:Fin 10→F} (size:U.card=10)
      (uz:U.image z=pts d) (ui:Function.Injective u) (incl:∀j,u j∈pts d):
      ∃f:Fin 10→V,Function.Injective f ∧ Finset.univ.image f=U ∧ (∀i,f i∈U) ∧ ∀i,z (f i)=u i:=by
    have ex (j):∃x,x∈U ∧ z x=u j:=Finset.mem_image.mp (uz ▸ incl j)
    choose m mm me using ex
    have inj:Function.Injective m:=fun i j h=>ui ((me i).symm.trans ((congrArg z h).trans (me j)))
    have sub:Finset.univ.image m⊆U:=Finset.image_subset_iff.mpr (fun j _=>mm j)
    exact ⟨m,inj,Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin,size]),mm,me⟩
  obtain ⟨x,xi,xa,xm,xe⟩:=lift a pa vi vs
  obtain ⟨y,yi,yb,ym,ye⟩:=lift b lb wi ws
  refine ⟨k,⟨⟨x,y,xi,yi,xa,yb,?_⟩⟩⟩
  intro i j;rw [←link (xm i) (ym j),xe,ye,ed]
end Cached8101.Plane21
#print axioms Cached8101.Plane21.getSquareIndex
