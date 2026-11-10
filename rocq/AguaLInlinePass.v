(** Exact leaf selection, frame sizing, indexed environment and round
    construction of Compiler/Inline.lean. Semantic refinement is separate. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import AguaL AguaLTemps AguaLAllocationUses AguaLFunctionTrees AguaLCompilerWF
  AguaLInlineBody AguaLInlineBounds.
Import ListNotations AguaL AguaLTemps AguaLAllocationUses AguaLFunctionTrees AguaLCompilerWF
  AguaLInlineBody AguaLInlineBounds.
Open Scope nat_scope.
Set Implicit Arguments.
Module AguaLInlinePass.
Fixpoint exprSize e := match e with
| Binary _ a b|CmpW _ a b|Ld64T _ a b|Ld32T _ a b|Ld32H _ a b _=>1+exprSize a+exprSize b
| Ld8 _ i|Ld64 _ i|Ldc _ i|Len64T _ i|Ld8x8 _ i=>1+exprSize i|_=>1 end.
Fixpoint condSize c := match c with
| Compare _ a b=>1+exprSize a+exprSize b|CAnd p q|COr p q=>1+condSize p+condSize q|CNot p=>1+condSize p end.
Fixpoint argsSize es := match es with []=>0|e::es=>exprSize e+argsSize es end.
Fixpoint stmtSize s := match s with
| Seq s t=>stmtSize s+stmtSize t|Ite c s t=>1+condSize c+stmtSize s+stmtSize t
| While c s=>2+condSize c+stmtSize s
| Assign _ e|GSet _ e|Stop e=>1+exprSize e
| Return es|Call _ _ es=>1+argsSize es
| St8 _ i e|St64 _ i e=>1+exprSize i+exprSize e
| St64T _ t i e|St32T _ t i e=>1+exprSize t+exprSize i+exprSize e|_=>2 end.
Definition environment := string->option fundecl.
Fixpoint inlineStmt (env:environment) o s := match s with
| Seq a b=>Seq (inlineStmt env o a) (inlineStmt env o b)
| Ite c a b=>Ite c (inlineStmt env o a) (inlineStmt env o b)
| While c a=>While c (inlineStmt env o a)
| Call xs f args=>match env f with Some fd=>match inlineBody o fd xs args with Some inlined=>inlined|None=>s end|None=>s end
| _=>s end.
Fixpoint regionSize (env:environment) s := match s with
| Seq a b|Ite _ a b=>Nat.max (regionSize env a) (regionSize env b)
| While _ a=>regionSize env a|Call _ f _=>match env f with Some fd=>nlocals fd|None=>0 end|_=>0 end.
Definition enlargedFunction (env:environment) fd :=
  let o:=Nat.max (nlocals fd) (stmtBound (body fd)) in
  FunDecl (nparams fd) (o+regionSize env (body fd)) (inlineStmt env o (body fd)).
Definition inlineFunction env fd :=
  let fd':=enlargedFunction env fd in if 8*frameWords fd'+8 <? maxOff then fd' else fd.
Definition inlineFunctionBinary env fd :=
  let fd':=enlargedFunction env fd in if Z.ltb (8*Z.of_nat (frameWords fd')+8)%Z (2^28)%Z then fd' else fd.
Fixpoint indexTreeFrom i (p:program) : option ntree := match p with
| []=>Some TLeaf|(f,_)::p=>match indexTreeFrom (i+1) p with Some t=>treeInsert (nameCode f) i t|None=>None end end.
Definition indexTree p := indexTreeFrom 0 p.
Definition leafOk threshold fd := negb (stmtCalls (body fd)) && (stmtSize (body fd)<=?threshold).
Definition environmentOf threshold tree (p:program) : environment := fun f=>
  match treeFind (nameCode f) tree with Some i=>match nth_error p i with Some (_,fd)=>if leafOk threshold fd then Some fd else None|None=>None end|None=>None end.
Definition inlineRound threshold tree p := map (fun entry=>(fst entry,inlineFunction (environmentOf threshold tree p) (snd entry))) p.
Definition inlineRoundBinary threshold tree p := map (fun entry=>(fst entry,inlineFunctionBinary (environmentOf threshold tree p) (snd entry))) p.
Fixpoint inlineProgram threshold tree rounds p := match rounds with O=>p|Datatypes.S n=>inlineProgram threshold tree n (inlineRound threshold tree p) end.
Theorem binary_inline_function_correct env fd : inlineFunctionBinary env fd=inlineFunction env fd.
Proof.
  unfold inlineFunctionBinary,inlineFunction.
  assert (Bound:Nat.ltb (8*frameWords (enlargedFunction env fd)+8) maxOff=
    Z.ltb (8*Z.of_nat (frameWords (enlargedFunction env fd))+8)%Z (2^28)%Z).
  { apply Bool.eq_true_iff_eq; rewrite Nat.ltb_lt,Z.ltb_lt.
    unfold maxOff; rewrite Nat2Z.inj_lt,!Nat2Z.inj_add,!Nat2Z.inj_mul,Nat2Z.inj_pow; reflexivity. }
  rewrite Bound; reflexivity.
Qed.
Theorem binary_inline_round_correct threshold tree p : inlineRoundBinary threshold tree p=inlineRound threshold tree p.
Proof.
  unfold inlineRoundBinary,inlineRound; apply map_ext; intros [f fd]; cbn [fst snd]; rewrite binary_inline_function_correct; reflexivity.
Qed.
Print Assumptions binary_inline_round_correct.
End AguaLInlinePass.
