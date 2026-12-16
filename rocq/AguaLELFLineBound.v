(** All possible ELF messages, including UTF-8 octets, fit the bounded
    reader. An actual request is one complete line ending in LF. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64OutputLiterals X64OutputReason
  AguaLStatementContract AguaLAbortClass AguaLSourceOutput AguaLPrintedArgs
  AguaLELFPrintBytes.
Import ListNotations X64Words X64 X64OutputLiterals X64OutputReason
  AguaLStatementContract AguaLAbortClass AguaLSourceOutput AguaLPrintedArgs
  AguaLELFPrintBytes.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module AguaLELFLineBound.

Definition content := forallb (fun z : Z => (32 <=? z) && (z <? 256)).
Definition short row :=
  (List.length (message row) <=? 201)%nat && content (message row).
Lemma literal_table : forallb short rows = true.
Proof. vm_compute. reflexivity. Qed.

Local Opaque rows tag why reason U W.
Lemma message_ok i row :
  nth_error rows i = Some row ->
  (List.length (message row) <= 201)%nat /\ content (message row) = true.
Proof.
  intro At. pose proof literal_table as All.
  apply forallb_forall with (x:=row) in All; [|exact (nth_error_In _ _ At)].
  unfold short in All. now rewrite Bool.andb_true_iff, Nat.leb_le in All.
Qed.

Lemma prefix_ok z :
  (List.length (AguaLELFPrintBytes.prefix z) <= 8)%nat /\
  content (AguaLELFPrintBytes.prefix z) = true.
Proof.
  unfold AguaLELFPrintBytes.prefix. destruct (z =? 2),(z =? 1);
    split; try reflexivity; cbn [List.length]; lia.
Qed.

Lemma separator_ok z :
  (List.length (separator z) <= 2)%nat /\ content (separator z) = true.
Proof.
  unfold separator. destruct (z =? 0); split; try reflexivity;
    cbn [emptyText colonText List.length]; lia.
Qed.

Definition Line xs := exists body : list Z,
  xs = body ++ [10] /\ (List.length body <= 211)%nat /\ content body = true.

Theorem complete l input pins d :
  SourceEvidence input pins l -> CallStrings d l -> Line (lineBytes l).
Proof.
  destruct l as [| |v|e]; intros Ev Args.
  - exists exhaustText. split; [reflexivity|]. split; [change (9 <= 211)%nat; lia|reflexivity].
  - exists acceptText. split; [reflexivity|]. split; [change (6 <= 211)%nat; lia|reflexivity].
  - destruct Ev as [One _]. subst v. unfold lineBytes. rewrite X64Words.eqb_refl.
    exists [111;107;32;49]. split; [reflexivity|]. split; [change (4 <= 211)%nat; lia|reflexivity].
  - destruct Args as (_ & _ & _ & row & At & _).
    unfold lineBytes. cbv zeta. rewrite At.
    set (x := errorCode e).
    destruct (message_ok _ _ At) as [Size Good].
    destruct (prefix_ok (tag x)) as [TagSize TagGood].
    destruct (separator_ok (why x)) as [SepSize SepGood].
    exists (AguaLELFPrintBytes.prefix (tag x) ++ separator (why x) ++ message row).
    split; [now rewrite !List.app_assoc|]. split.
    + rewrite !List.length_app. lia.
    + unfold content in *. now rewrite !forallb_app,TagGood,SepGood,Good.
Qed.

Lemma length_ok xs : Line xs -> (List.length xs <= 212)%nat.
Proof.
  intros (body & -> & Size & _). rewrite List.length_app. cbn [List.length]. lia.
Qed.

Lemma incomplete xs cap :
  Line xs -> (cap < List.length xs)%nat -> ~ In 10 (firstn cap xs).
Proof.
  intros (body & -> & _ & Clean) Cut Hit.
  rewrite List.length_app in Cut. cbn [List.length] in Cut.
  rewrite firstn_app in Hit. replace (cap - List.length body)%nat with O in Hit by lia.
  cbn [firstn] in Hit. rewrite List.app_nil_r in Hit.
  assert (Bad : In 10 body).
  { rewrite <- (firstn_skipn cap body). apply in_or_app. now left. }
  unfold content in Clean. apply forallb_forall with (x:=10) in Clean; [discriminate|exact Bad].
Qed.

End AguaLELFLineBound.
Print Assumptions AguaLELFLineBound.literal_table AguaLELFLineBound.complete
  AguaLELFLineBound.length_ok AguaLELFLineBound.incomplete.
