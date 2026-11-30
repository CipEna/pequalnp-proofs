import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Adj
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14MinColumns
namespace Cached8101.Plane21
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
def Embeds (a b:Nat) (k:Fin 9):Prop:=
  ∃p l:Fin 10→F,Function.Injective p ∧ Function.Injective l ∧
    (∀i,p i∈pts a) ∧ (∀j,l j∈pts b) ∧ (∀i j,inc (p i) (l j)=squareAdj k i j)
theorem shape1023_1047552: Embeds 1023 1047552 0:=by
  refine ⟨(fun i=>(#[0,1,2,4,8,6,3,9,5,7]:Array F)[i.val]!),(fun i=>(#[17,18,19,15,11,13,16,10,14,12]:Array F)[i.val]!),?_⟩
  decide +kernel
theorem shape1023_2079744: Embeds 1023 2079744 0:=by
  refine ⟨(fun i=>(#[1,2,9,4,8,6,7,0,5,3]:Array F)[i.val]!),(fun i=>(#[18,19,16,15,11,13,17,12,20,10]:Array F)[i.val]!),?_⟩
  decide +kernel
theorem shape1023_2087936: Embeds 1023 2087936 1:=by
  refine ⟨(fun i=>(#[1,2,8,4,6,0,9,3,7,5]:Array F)[i.val]!),(fun i=>(#[18,19,15,11,17,16,20,14,10,12]:Array F)[i.val]!),?_⟩
  decide +kernel
theorem shape1023_2092032: Embeds 1023 2092032 2:=by
  refine ⟨(fun i=>(#[1,2,7,9,4,8,6,5,0,3]:Array F)[i.val]!),(fun i=>(#[18,19,16,14,15,11,13,17,10,20]:Array F)[i.val]!),?_⟩
  decide +kernel
theorem shape1023_2094080: Embeds 1023 2094080 3:=by
  refine ⟨(fun i=>(#[4,1,2,6,8,0,9,3,7,5]:Array F)[i.val]!),(fun i=>(#[18,19,15,13,17,16,20,14,10,12]:Array F)[i.val]!),?_⟩
  decide +kernel
theorem shape1023_2095104: Embeds 1023 2095104 2:=by
  refine ⟨(fun i=>(#[1,2,3,0,4,8,6,5,9,7]:Array F)[i.val]!),(fun i=>(#[18,19,17,20,15,11,13,16,12,14]:Array F)[i.val]!),?_⟩
  decide +kernel
theorem shape1535_2095104: Embeds 1535 2095104 4:=by
  refine ⟨(fun i=>(#[1,2,5,7,3,4,0,6,10,8]:Array F)[i.val]!),(fun i=>(#[18,19,14,12,20,11,17,13,15,16]:Array F)[i.val]!),?_⟩
  decide +kernel
theorem shape2559_2093568: Embeds 2559 2093568 5:=by
  refine ⟨(fun i=>(#[1,11,3,0,4,2,5,7,6,8]:Array F)[i.val]!),(fun i=>(#[16,18,17,20,19,9,14,12,15,13]:Array F)[i.val]!),?_⟩
  decide +kernel
theorem shape33535_1029137: Embeds 33535 1029137 6:=by
  refine ⟨(fun i=>(#[2,6,9,15,3,7,0,1,4,5]:Array F)[i.val]!),(fun i=>(#[19,13,16,15,17,18,10,12,4,0]:Array F)[i.val]!),?_⟩
  decide +kernel
theorem shape33535_1029140: Embeds 33535 1029140 6:=by
  refine ⟨(fun i=>(#[0,1,9,15,4,7,2,6,3,5]:Array F)[i.val]!),(fun i=>(#[17,18,16,15,19,13,4,12,10,2]:Array F)[i.val]!),?_⟩
  decide +kernel
theorem shape33535_1029144: Embeds 33535 1029144 7:=by
  refine ⟨(fun i=>(#[0,1,2,6,9,15,3,4,7,5]:Array F)[i.val]!),(fun i=>(#[17,18,19,13,16,15,10,4,12,3]:Array F)[i.val]!),?_⟩
  decide +kernel
theorem shape33535_1029200: Embeds 33535 1029200 6:=by
  refine ⟨(fun i=>(#[0,2,9,15,3,4,1,6,7,5]:Array F)[i.val]!),(fun i=>(#[17,19,16,15,18,13,10,4,12,6]:Array F)[i.val]!),?_⟩
  decide +kernel
theorem shape33535_1029264: Embeds 33535 1029264 6:=by
  refine ⟨(fun i=>(#[1,6,9,15,3,4,0,2,7,5]:Array F)[i.val]!),(fun i=>(#[18,13,16,15,17,19,10,4,12,7]:Array F)[i.val]!),?_⟩
  decide +kernel
theorem shape33535_1029392: Embeds 33535 1029392 6:=by
  refine ⟨(fun i=>(#[0,2,6,15,4,7,1,9,3,5]:Array F)[i.val]!),(fun i=>(#[17,19,13,15,18,16,4,12,10,8]:Array F)[i.val]!),?_⟩
  decide +kernel
theorem shape33535_1029648: Embeds 33535 1029648 6:=by
  refine ⟨(fun i=>(#[0,1,6,15,3,7,2,9,4,5]:Array F)[i.val]!),(fun i=>(#[17,18,13,15,19,16,10,12,4,9]:Array F)[i.val]!),?_⟩
  decide +kernel
theorem shape33535_1031184: Embeds 33535 1031184 6:=by
  refine ⟨(fun i=>(#[0,1,2,9,3,7,6,15,4,5]:Array F)[i.val]!),(fun i=>(#[17,18,19,16,13,15,10,12,4,11]:Array F)[i.val]!),?_⟩
  decide +kernel
theorem shape33535_1045520: Embeds 33535 1045520 6:=by
  refine ⟨(fun i=>(#[0,1,2,6,3,4,9,15,7,5]:Array F)[i.val]!),(fun i=>(#[17,18,19,13,16,15,10,4,12,14]:Array F)[i.val]!),?_⟩
  decide +kernel
theorem shape33535_2077712: Embeds 33535 2077712 6:=by
  refine ⟨(fun i=>(#[1,2,6,9,4,7,0,15,3,5]:Array F)[i.val]!),(fun i=>(#[18,19,13,16,17,15,4,12,10,20]:Array F)[i.val]!),?_⟩
  decide +kernel
theorem shape69887_1041936: Embeds 69887 1041936 8:=by
  refine ⟨(fun i=>(#[1,6,7,16,0,3,12,5,2,4]:Array F)[i.val]!),(fun i=>(#[18,13,14,15,16,17,10,19,4,9]:Array F)[i.val]!),?_⟩
  decide +kernel
theorem shape69887_1566224: Embeds 69887 1566224 8:=by
  refine ⟨(fun i=>(#[1,6,7,16,2,12,4,0,5,3]:Array F)[i.val]!),(fun i=>(#[18,13,14,15,16,9,17,4,20,10]:Array F)[i.val]!),?_⟩
  decide +kernel
theorem shape69887_1959440: Embeds 69887 1959440 8:=by
  refine ⟨(fun i=>(#[1,6,7,16,0,12,3,2,5,4]:Array F)[i.val]!),(fun i=>(#[18,13,14,15,16,20,19,10,9,4]:Array F)[i.val]!),?_⟩
  decide +kernel
theorem shape69887_2089488: Embeds 69887 2089488 8:=by
  refine ⟨(fun i=>(#[1,6,7,16,3,5,0,4,12,2]:Array F)[i.val]!),(fun i=>(#[18,13,14,15,16,20,4,17,9,19]:Array F)[i.val]!),?_⟩
  decide +kernel
theorem shape69887_2090000: Embeds 69887 2090000 8:=by
  refine ⟨(fun i=>(#[1,6,7,16,2,4,12,5,0,3]:Array F)[i.val]!),(fun i=>(#[18,13,14,15,16,19,4,17,10,20]:Array F)[i.val]!),?_⟩
  decide +kernel
theorem shape69887_2090496: Embeds 69887 2090496 8:=by
  refine ⟨(fun i=>(#[1,6,7,16,4,5,2,3,12,0]:Array F)[i.val]!),(fun i=>(#[18,13,14,15,16,9,10,19,20,17]:Array F)[i.val]!),?_⟩
  decide +kernel
end Cached8101.Plane21
