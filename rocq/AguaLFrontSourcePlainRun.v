(** The actual maximal plain run factors the source unescape computation:
    the copied prefix is unchanged and decoding resumes at its first slash. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaLFrontPlainScan AguaLFrontInputList Scan ScanEscapeStep.
Import ListNotations X64Words AguaLFrontPlainScan AguaLFrontInputList.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontSourcePlainRun.
Definition byteNaturals input:=map(fun b=>Z.to_nat(UB b))input.
Lemma unescape_plain_prefix prefix rest : Forall(fun b=>b<>92)prefix ->
  Scan.unescape(prefix++rest)=option_map(app prefix)(Scan.unescape rest).
Proof.
  intro Plain;induction Plain;[cbn[app];destruct(Scan.unescape rest);reflexivity|].
  cbn[app];rewrite ScanEscapeStep.unescape_raw by exact H;rewrite IHPlain.
  destruct(Scan.unescape rest);reflexivity.
Qed.
Theorem source_plain_run input :
  Scan.unescape(byteNaturals input)=
    option_map(app(byteNaturals(firstn(plainCount input)input)))
      (Scan.unescape(byteNaturals(skipn(plainCount input)input))).
Proof.
  pose proof(plain_count_prefix input)as Plain.
  assert(Natural:Forall(fun b=>b<>92)(byteNaturals(firstn(plainCount input)input))).
  { unfold byteNaturals;apply Forall_map;apply Forall_impl with(P:=fun b=>(UB b<>92)%Z);
      [|exact Plain].
    intros b NotSlash Eq;apply NotSlash;pose proof(UB_range b);lia. }
  rewrite <-(firstn_skipn(plainCount input)input)at 1.
  unfold byteNaturals at 1;rewrite map_app;apply unescape_plain_prefix;exact Natural.
Qed.
Theorem source_plain_boundary input : (plainCount input<List.length input)%nat ->
  nth(plainCount input)(byteNaturals input)0=92.
Proof.
  intro Inside;unfold byteNaturals.
  change 0 with(Z.to_nat(UB(B 0))).
  rewrite (@map_nth byte nat(fun b=>Z.to_nat(UB b))input(B 0)(plainCount input)),
    (plain_count_stop input Inside);reflexivity.
Qed.
Print Assumptions source_plain_run.
Print Assumptions source_plain_boundary.
End AguaLFrontSourcePlainRun.
