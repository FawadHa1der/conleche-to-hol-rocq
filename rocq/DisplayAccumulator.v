(** Source Display.Acc character accounting and cap from Kernel/Name.lean.
    Output and pieces are Unicode codepoint lists; UTF8 encoding is separate. *)
From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes ScanDecimalRender.
Import ListNotations.
Open Scope nat_scope.
Unset Implicit Arguments.
Module DisplayAccumulator.
Record Acc:=mkAcc{out:list nat;len:nat;dropped:nat;full:bool}.
Definition empty:=mkAcc [] 0 0 false.
Definition maxLen:=512.
Definition piece a p raw:=
  if full a || (maxLen <? len a+length p) then
    mkAcc(out a)(len a)(dropped a+raw)true
  else mkAcc(out a++p)(len a+length p)(dropped a)(full a).
Definition chars a s:=fold_left(fun a c=>piece a[c]1)s a.
Definition finish a:=if full a then
  out a++[8230;91]++ScanDecimalRender.digits(dropped a)++ScanTypes.bytes(" more characters]"%string)
  else out a.
Definition Valid a:=len a=length(out a) /\ len a<=maxLen.
Theorem empty_valid:Valid empty.
Proof. split;cbn;lia. Qed.
Theorem piece_valid a p raw:Valid a->Valid(piece a p raw).
Proof.
  intros [Len Bound];unfold piece;destruct(full a||(maxLen<?len a+length p))eqn:E.
  - split;assumption.
  - apply orb_false_iff in E as[_ E];apply Nat.ltb_ge in E.
    split;cbn;[rewrite length_app;lia|assumption].
Qed.
Theorem chars_valid s a:Valid a->Valid(chars a s).
Proof.
  revert a;induction s as[|c s IH];intros a V;cbn[chars fold_left];[exact V|].
  apply IH;apply piece_valid;exact V.
Qed.
Theorem piece_full a p raw:full a=true->
  piece a p raw=mkAcc(out a)(len a)(dropped a+raw)true.
Proof. intro E;unfold piece;rewrite E;reflexivity. Qed.
Theorem chars_full s a:full a=true->
  chars a s=mkAcc(out a)(len a)(dropped a+length s)true.
Proof.
  revert a;induction s as[|c s IH];intros a Full.
  - destruct a;cbn in *;subst;unfold chars;cbn;rewrite Nat.add_0_r;reflexivity.
  - change(chars(piece a[c]1)s=mkAcc(out a)(len a)(dropped a+length(c::s))true).
    rewrite piece_full by assumption;rewrite IH by reflexivity;cbn;f_equal;lia.
Qed.
Theorem piece_prefix a p raw:exists suffix,out(piece a p raw)=out a++suffix.
Proof.
  unfold piece;destruct(full a||(maxLen<?len a+length p));cbn.
  - exists[];now rewrite app_nil_r.
  - exists p;reflexivity.
Qed.
Theorem chars_prefix s a:exists suffix,out(chars a s)=out a++suffix.
Proof.
  revert a;induction s as[|c s IH];intros a.
  - exists[];unfold chars;cbn;now rewrite app_nil_r.
  - change(exists suffix,out(chars(piece a[c]1)s)=out a++suffix).
    destruct(IH(piece a[c]1))as[ys Y];destruct(piece_prefix a[c]1)as[xs X].
    exists(xs++ys);rewrite Y,X,app_assoc;reflexivity.
Qed.
End DisplayAccumulator.
Print Assumptions DisplayAccumulator.chars_valid.
Print Assumptions DisplayAccumulator.chars_full.
