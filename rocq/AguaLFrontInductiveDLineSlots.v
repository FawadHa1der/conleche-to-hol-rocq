(** The literal inductive branch passes the parser's retained input cursor. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLRestoreStep AguaLFrontApplyDLineCode.
Import ListNotations X64Words AguaL AguaLRestoreStep AguaLFrontApplyDLineCode.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveDLineSlots.
Theorem dline_inductive_tail p k s ls values index:
 hd(W 0)values=W 25->nth 1 values(W 0)=index->
 restoreStep p k applyDLineTail s(assignLocals ls[1%nat;2%nat;3%nat;4%nat;5%nat;6%nat;7%nat;8%nat]values)=
 (r<-invoke p k "apply_ind"[index]s;;let '(_,final):=r in Ok([W 0],final)).
Proof.
 intros Tag Index;unfold applyDLineTail.
 rewrite(restore_guard p k(Compare Eq(Var 1)(Const(W 0)))(W 0)applyDLineKind s
 (assignLocals ls[1%nat;2%nat;3%nat;4%nat;5%nat;6%nat;7%nat;8%nat]values)false).
 2:{ cbn[evalC evalCmp evalE bind locals assignLocals Nat.eqb];rewrite Tag;reflexivity. }
 cbn beta iota zeta;unfold applyDLineKind.
 rewrite(restore_ite_sequence p k(Compare Eq(Var 1)(Const(W 25)))
 (Seq(Call[9%nat]"apply_ind"[Var 2])(Return[Const(W 0)]))Skip applyDLineFinish s
 (assignLocals ls[1%nat;2%nat;3%nat;4%nat;5%nat;6%nat;7%nat;8%nat]values)true).
 2:{ cbn[evalC evalCmp evalE bind locals assignLocals Nat.eqb];rewrite Tag;reflexivity. }
 unfold restoreStep;cbn[step evalArgs evalE bind locals assignLocals Nat.eqb].
 replace(hd(W 0)(tl values))with index by(rewrite <-Index;destruct values as[|a[|b rest]];reflexivity).
 unfold invoke;cbn[heap];destruct(lookup p "apply_ind")as[fd|];[|reflexivity].
 destruct(k(body fd)(State(heap s)(localsInit[index])))as[[signal after]|error];destruct s;reflexivity.
Qed.
End AguaLFrontInductiveDLineSlots.
Print Assumptions AguaLFrontInductiveDLineSlots.dline_inductive_tail.
