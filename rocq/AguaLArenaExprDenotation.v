(** Defined finite readback of every expression constructor. Recursive
    expression interpretation is computed here; name, level and level-list
    interfaces are instantiated separately by their concrete arena readers. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import X64Words AguaLArenaExprGraph.
Import X64Words AguaLArenaExprGraph.
Unset Implicit Arguments.
Module AguaLArenaExprDenotation.
Inductive exprTree(N L:Type):Type:=
 |TreeBvar(i:nat)|TreeFvar(i:nat)(ty:exprTree N L)|TreeSort(u:L)|TreeConst(n:N)(us:list L)
 |TreeApp(fn arg:exprTree N L)|TreeLam(ty body:exprTree N L)|TreeForall(ty body:exprTree N L)
 |TreeLet(ty value body:exprTree N L)|TreeLit(lit:exprLiteral)|TreeProj(n:N)(i:nat)(value:exprTree N L).
Arguments TreeBvar {N L} _.
Arguments TreeFvar {N L} _ _.
Arguments TreeSort {N L} _.
Arguments TreeConst {N L} _ _.
Arguments TreeApp {N L} _ _.
Arguments TreeLam {N L} _ _.
Arguments TreeForall {N L} _ _.
Arguments TreeLet {N L} _ _ _.
Arguments TreeLit {N L} _.
Arguments TreeProj {N L} _ _ _.
Definition exprOpt2 {A B C}(f:A->B->C)(a:option A)(b:option B):option C:=
 match a,b with Some x,Some y=>Some(f x y)|_,_=>None end.
Definition exprOpt3 {A B C D}(f:A->B->C->D)(a:option A)(b:option B)(c:option C):option D:=
 match a,b,c with Some x,Some y,Some z=>Some(f x y z)|_,_,_=>None end.
Fixpoint denoteExpr N L(names:word->option N)(levels:word->option L)(lists:word->option(list L))graph fuel h:option(exprTree N L):=
 match fuel with O=>None|Datatypes.S rest=>match exprView graph h with
 |None=>None
 |Some(NodeBvar i)=>Some(TreeBvar(Z.to_nat(U i)))
 |Some(NodeFvar i ty)=>option_map(TreeFvar(Z.to_nat(U i)))(denoteExpr N L names levels lists graph rest ty)
 |Some(NodeSort u)=>option_map TreeSort(levels u)
 |Some(NodeConst n us)=>exprOpt2 TreeConst(names n)(lists us)
 |Some(NodeApp fn arg)=>exprOpt2 TreeApp(denoteExpr N L names levels lists graph rest fn)(denoteExpr N L names levels lists graph rest arg)
 |Some(NodeLam ty body)=>exprOpt2 TreeLam(denoteExpr N L names levels lists graph rest ty)(denoteExpr N L names levels lists graph rest body)
 |Some(NodeForall ty body)=>exprOpt2 TreeForall(denoteExpr N L names levels lists graph rest ty)(denoteExpr N L names levels lists graph rest body)
 |Some(NodeLet ty value body)=>exprOpt3 TreeLet(denoteExpr N L names levels lists graph rest ty)
   (denoteExpr N L names levels lists graph rest value)(denoteExpr N L names levels lists graph rest body)
 |Some(NodeLit lit)=>Some(TreeLit lit)
 |Some(NodeProj n i value)=>exprOpt2(fun name target=>TreeProj name(Z.to_nat(U i))target)
   (names n)(denoteExpr N L names levels lists graph rest value)
 end end.
Inductive ExprDenotes N L(names:word->option N)(levels:word->option L)(lists:word->option(list L))graph:word->exprTree N L->Prop:=
 |denotes_bvar h i:exprView graph h=Some(NodeBvar i)->ExprDenotes N L names levels lists graph h(TreeBvar(Z.to_nat(U i)))
 |denotes_fvar h i ty a:exprView graph h=Some(NodeFvar i ty)->ExprDenotes N L names levels lists graph ty a->
   ExprDenotes N L names levels lists graph h(TreeFvar(Z.to_nat(U i))a)
 |denotes_sort h u a:exprView graph h=Some(NodeSort u)->levels u=Some a->ExprDenotes N L names levels lists graph h(TreeSort a)
 |denotes_const h n us a bs:exprView graph h=Some(NodeConst n us)->names n=Some a->lists us=Some bs->
   ExprDenotes N L names levels lists graph h(TreeConst a bs)
 |denotes_app h fn arg a b:exprView graph h=Some(NodeApp fn arg)->ExprDenotes N L names levels lists graph fn a->
   ExprDenotes N L names levels lists graph arg b->ExprDenotes N L names levels lists graph h(TreeApp a b)
 |denotes_lam h ty body a b:exprView graph h=Some(NodeLam ty body)->ExprDenotes N L names levels lists graph ty a->
   ExprDenotes N L names levels lists graph body b->ExprDenotes N L names levels lists graph h(TreeLam a b)
 |denotes_forall h ty body a b:exprView graph h=Some(NodeForall ty body)->ExprDenotes N L names levels lists graph ty a->
   ExprDenotes N L names levels lists graph body b->ExprDenotes N L names levels lists graph h(TreeForall a b)
 |denotes_let h ty value body a b c:exprView graph h=Some(NodeLet ty value body)->ExprDenotes N L names levels lists graph ty a->
   ExprDenotes N L names levels lists graph value b->ExprDenotes N L names levels lists graph body c->
   ExprDenotes N L names levels lists graph h(TreeLet a b c)
 |denotes_lit h lit:exprView graph h=Some(NodeLit lit)->ExprDenotes N L names levels lists graph h(TreeLit lit)
 |denotes_proj h n i value a b:exprView graph h=Some(NodeProj n i value)->names n=Some a->
   ExprDenotes N L names levels lists graph value b->ExprDenotes N L names levels lists graph h(TreeProj a(Z.to_nat(U i))b).
Fixpoint exprDepth N L(tree:exprTree N L):nat:=match tree with
 |TreeBvar _|TreeSort _|TreeConst _ _|TreeLit _=>1
 |TreeFvar _ ty|TreeProj _ _ ty=>Datatypes.S(exprDepth N L ty)
 |TreeApp a b|TreeLam a b|TreeForall a b=>Datatypes.S(Nat.max(exprDepth N L a)(exprDepth N L b))
 |TreeLet a b c=>Datatypes.S(Nat.max(exprDepth N L a)(Nat.max(exprDepth N L b)(exprDepth N L c)))end.
End AguaLArenaExprDenotation.
