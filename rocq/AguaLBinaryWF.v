(** Binary arithmetic for the executable WF bounds. The compiler's original
    boolean predicate is unchanged, and equality is proved structurally. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import AguaL AguaLTemps AguaLCompileExpr AguaLBulkOperands AguaLTable AguaLCompilerWF.
Import ListNotations AguaLTemps AguaLCompileExpr AguaLBulkOperands AguaLTable AguaLCompilerWF.
Open Scope nat_scope.
Set Implicit Arguments.
Module AguaLBinaryWF.
Definition binaryByteSourceWF t s := match s with AguaL.ArrBytes a=>dom8 t a|AguaL.RomBytes bytes=>romContains t bytes && Z.ltb (Z.of_nat (List.length bytes)) (2^31)%Z end.
Fixpoint binaryExprWF nl t e := match e with
| AguaL.Const _=>true|AguaL.Var x=>x <? nl
| AguaL.Binary _ a b|AguaL.CmpW _ a b=>binaryExprWF nl t a && binaryExprWF nl t b
| AguaL.Ld8 a i=>dom8 t a && binaryExprWF nl t i
| AguaL.Ld64 a i=>dom64 t (AguaL.tier0 a) && binaryExprWF nl t i
| AguaL.Len8 a=>dom8 t a|AguaL.Len64 a=>dom64 t (AguaL.tier0 a)
| AguaL.Ldc bytes i=>romContains t bytes && binaryExprWF nl t i
| AguaL.Glob g=>g <? ng t
| AguaL.Ld64T a tier i|AguaL.Ld32H a tier i _=>dom64 t (tier1 a) && binaryExprWF nl t tier && binaryExprWF nl t i
| AguaL.Len64T a tier=>dom64 t (tier1 a) && binaryExprWF nl t tier
| AguaL.Ld8x8 s i=>binaryByteSourceWF t s && binaryExprWF nl t i
| AguaL.Ld32T a tier i=>tier32Ok t a tier && binaryExprWF nl t tier && binaryExprWF nl t i
end.
Fixpoint binaryCondWF nl t c := match c with
| AguaL.Compare _ a b=>binaryExprWF nl t a && binaryExprWF nl t b
| AguaL.CAnd p q|AguaL.COr p q=>binaryCondWF nl t p && binaryCondWF nl t q|AguaL.CNot p=>binaryCondWF nl t p end.
Definition binaryWarrWF nl t a := match a with AguaL.Plain a=>dom64 t (AguaL.tier0 a)
| AguaL.Tier a tier=>dom64 t (tier1 a) && isBlockOperand tier && binaryExprWF nl t tier end.
Definition binaryOperandWF nl t e := isBlockOperand e && binaryExprWF nl t e.
Fixpoint binaryStmtWF p nl t s := match s with
| AguaL.Skip|AguaL.Break=>true
| AguaL.Stop e=>binaryExprWF nl t e
| AguaL.Assign x e=>(x <? nl) && binaryExprWF nl t e
| AguaL.St8 a i e=>dom8 t a && binaryExprWF nl t i && binaryExprWF nl t e
| AguaL.St64 a i e=>dom64 t (AguaL.tier0 a) && binaryExprWF nl t i && binaryExprWF nl t e
| AguaL.Seq a b=>binaryStmtWF p nl t a && binaryStmtWF p nl t b
| AguaL.Ite c a b=>binaryCondWF nl t c && binaryStmtWF p nl t a && binaryStmtWF p nl t b
| AguaL.While c a=>binaryCondWF nl t c && binaryStmtWF p nl t a
| AguaL.Return es=>forallb (binaryExprWF nl t) es && (List.length es <=? nres t)
| AguaL.Call xs f args=>forallb (fun x=>x <? nl) xs && (List.length xs <=? nres t) && forallb (binaryExprWF nl t) args &&
  match AguaL.lookup p f with Some fd=>Nat.eqb (List.length args) (AguaL.nparams fd)|None=>false end
| AguaL.GSet g e=>(g <? ng t) && binaryExprWF nl t e
| AguaL.St64T a tier i e=>dom64 t (tier1 a) && isSimple tier && binaryExprWF nl t tier && binaryExprWF nl t i && binaryExprWF nl t e
| AguaL.Copy64 da di sa si n=>binaryWarrWF nl t da && binaryOperandWF nl t di && binaryWarrWF nl t sa && binaryOperandWF nl t si && binaryOperandWF nl t n
| AguaL.Copy8W da di s si n=>binaryWarrWF nl t da && binaryOperandWF nl t di && binaryByteSourceWF t s && binaryOperandWF nl t si && binaryOperandWF nl t n
| AguaL.Scan8 x s i e classes=>(x <? nl) && binaryByteSourceWF t s && binaryOperandWF nl t i && binaryOperandWF nl t e &&
  Nat.eqb (List.length classes) 256 && romContains t classes
| AguaL.St32T a tier i e=>tier32Ok t a tier && isSimple tier && binaryExprWF nl t tier && binaryExprWF nl t i && binaryExprWF nl t e
end.
Definition binaryFunctionWF p t fd := (AguaL.nparams fd <=? AguaL.nlocals fd) && binaryStmtWF p (AguaL.nlocals fd) t (AguaL.body fd) &&
  Z.ltb (8*Z.of_nat (frameWords fd)+8)%Z (2^28)%Z.
Definition binaryProgramWF t p := forallb (fun entry=>binaryFunctionWF p t (snd entry)) p && namesUnique (map fst p) &&
  Z.ltb (16+24*Z.of_nat (nb t+nw t)+8*Z.of_nat (romWords t)+8*Z.of_nat (nxres t)+8*Z.of_nat (ng t))%Z (2^28)%Z.

Lemma nat_z_ltb n m : Nat.ltb n m=Z.ltb (Z.of_nat n) (Z.of_nat m).
Proof. apply Bool.eq_true_iff_eq; rewrite Nat.ltb_lt,Z.ltb_lt; lia. Qed.
Lemma binary_byte_source_wf_correct t s : binaryByteSourceWF t s=byteSourceWF t s.
Proof.
  destruct s; [reflexivity|]. unfold binaryByteSourceWF,byteSourceWF.
  rewrite nat_z_ltb,Nat2Z.inj_pow; reflexivity.
Qed.
Theorem binary_expr_wf_correct e nl t : binaryExprWF nl t e=exprWF nl t e.
Proof.
  induction e; cbn [binaryExprWF exprWF]; rewrite ?IHe,?IHe1,?IHe2,?binary_byte_source_wf_correct; reflexivity.
Qed.
Theorem binary_cond_wf_correct c nl t : binaryCondWF nl t c=condWF nl t c.
Proof.
  induction c; cbn [binaryCondWF condWF]; rewrite ?IHc,?IHc1,?IHc2,?binary_expr_wf_correct; reflexivity.
Qed.
Lemma binary_warr_wf_correct a nl t : binaryWarrWF nl t a=warrWF nl t a.
Proof. destruct a; cbn [binaryWarrWF warrWF]; rewrite ?binary_expr_wf_correct; reflexivity. Qed.
Lemma binary_operand_wf_correct e nl t : binaryOperandWF nl t e=operandWF nl t e.
Proof. unfold binaryOperandWF,operandWF; rewrite binary_expr_wf_correct; reflexivity. Qed.
Lemma binary_exprs_wf_correct es nl t : forallb (binaryExprWF nl t) es=forallb (exprWF nl t) es.
Proof. induction es; cbn [forallb]; [reflexivity|rewrite binary_expr_wf_correct,IHes; reflexivity]. Qed.
Theorem binary_stmt_wf_correct s p nl t : binaryStmtWF p nl t s=stmtWF p nl t s.
Proof.
  induction s; cbn [binaryStmtWF stmtWF]; rewrite ?IHs,?IHs1,?IHs2,?binary_expr_wf_correct,?binary_cond_wf_correct,
    ?binary_exprs_wf_correct,?binary_warr_wf_correct,?binary_operand_wf_correct,?binary_byte_source_wf_correct; reflexivity.
Qed.
Theorem binary_function_wf_correct p t fd : binaryFunctionWF p t fd=functionWF p t fd.
Proof.
  unfold binaryFunctionWF,functionWF; rewrite binary_stmt_wf_correct,nat_z_ltb.
  unfold maxOff; rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul,?Nat2Z.inj_add,Nat2Z.inj_pow; reflexivity.
Qed.
Lemma binary_functions_wf_correct (fds:AguaL.program) p t :
  forallb (fun entry=>binaryFunctionWF p t (snd entry)) fds=forallb (fun entry=>functionWF p t (snd entry)) fds.
Proof. induction fds; cbn [forallb]; [reflexivity|rewrite binary_function_wf_correct,IHfds; reflexivity]. Qed.
Theorem binary_program_wf_correct t p : binaryProgramWF t p=programWF t p.
Proof.
  unfold binaryProgramWF,programWF; rewrite binary_functions_wf_correct,nat_z_ltb.
  unfold maxOff; rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul,?Nat2Z.inj_add,Nat2Z.inj_pow; reflexivity.
Qed.
Print Assumptions binary_program_wf_correct.
End AguaLBinaryWF.
