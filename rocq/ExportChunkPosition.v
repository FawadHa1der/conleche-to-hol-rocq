(** The streaming state counts the input's actual newline bytes. Error
    locations after arbitrary successful prefixes therefore use the source
    driver's one-based line numbering, independently of chunk boundaries. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax Frontend ScanTypes Scan ExportC ExportLocated.
Import ListNotations ScanTypes.
Unset Implicit Arguments.
Module ExportChunkPosition.
Theorem feed_counter:forall input st carry number next tail lineNo,
  ExportLocated.feed st carry number input=inr(next,tail,lineNo)->
  lineNo=number+count_occ Nat.eq_dec input 10.
Proof.
  induction input as[|b rest ih];intros st carry number next tail lineNo run.
  - inversion run;subst;cbn[count_occ];lia.
  - cbn[ExportLocated.feed]in run;destruct(Nat.eqb b 10)eqn:sep.
    + apply Nat.eqb_eq in sep;subst b.
      destruct(ExportLocated.line st(S number)carry)as[error|mid];[discriminate|].
      pose proof(ih mid[](S number)next tail lineNo run)as count.
      cbn[count_occ];destruct(Nat.eq_dec 10 10);[lia|contradiction].
    + apply Nat.eqb_neq in sep;pose proof(ih st(carry++[b])number next tail lineNo run)as count.
      cbn[count_occ];destruct(Nat.eq_dec b 10);[contradiction|exact count].
Qed.
Theorem line_error_position:forall st carry number error,
  ExportLocated.line st number carry=inl error->ExportLocated.position error=number.
Proof.
  intros st carry number error run;unfold ExportLocated.line in run.
  destruct(Scan.scanRecord carry);[destruct(ExportC.applyLine st value)|];inversion run;reflexivity.
Qed.
Theorem failed_line_after_prefix:forall before after st carry number mid tail lineNo error,
  ExportLocated.feed st carry number before=inr(mid,tail,lineNo)->
  ExportLocated.line mid(S lineNo)tail=inl error->
  ExportLocated.feed st carry number(before++10::after)=inl error /\
  ExportLocated.position error=S(number+count_occ Nat.eq_dec before 10).
Proof.
  intros before after st carry number mid tail lineNo error prefix failure;split.
  - rewrite ExportLocated.feed_app,prefix;cbn[ExportLocated.bind ExportLocated.feed Nat.eqb].
    rewrite failure;reflexivity.
  - rewrite(line_error_position mid tail(S lineNo)error failure).
    rewrite(feed_counter before st carry number mid tail lineNo prefix);reflexivity.
Qed.
Theorem carry_no_newline:forall input st carry number next tail lineNo,
  ~In 10 carry->ExportLocated.feed st carry number input=inr(next,tail,lineNo)->~In 10 tail.
Proof.
  induction input as[|b rest ih];intros st carry number next tail lineNo clean run.
  - inversion run;subst;exact clean.
  - cbn[ExportLocated.feed]in run;destruct(Nat.eqb b 10)eqn:sep.
    + destruct(ExportLocated.line st(S number)carry)as[error|mid];[discriminate|].
      exact(ih mid[](S number)next tail lineNo(fun impossible=>impossible)run).
    + apply Nat.eqb_neq in sep;apply(ih st(carry++[b])number next tail lineNo);[|exact run].
      rewrite in_app_iff;intros[inside|inside];[exact(clean inside)|].
      destruct inside as[equal|impossible];[congruence|contradiction].
Qed.
End ExportChunkPosition.
Print Assumptions ExportChunkPosition.failed_line_after_prefix.
