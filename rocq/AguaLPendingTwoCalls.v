(** The ROM header arm cannot lose a previous group. Hence the checked
    alternatives collapse to just the ROM CI reader and the inductive
    checker. The bound is strict relative to the enclosing declaration. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLEnvRec AguaLErecAllocMeaning
  AguaLPendingDecode AguaLPendingOriginStep AguaLPendingLoss AguaLPendingSuffix
  AguaLPendingDeclSafe AguaLPendingDeclPath AguaLPendingPinRom AguaLPendingWriters
  AguaLPendingRomCv AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLEnvRec AguaLErecAllocMeaning
  AguaLPendingDecode AguaLPendingOriginStep AguaLPendingLoss AguaLPendingSuffix
  AguaLPendingDeclSafe AguaLPendingDeclPath AguaLPendingPinRom AguaLPendingWriters.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingTwoCalls.
Local Opaque AguaCheckerSourceProgram invoke exec U W decVG.

Definition Two name (args : list word) :=
  (name = "rci_ci" /\ exists src, args = [src]) \/
  (name = "check_ind_decl" /\ exists a b c d, args = [a;b;c;d]).

Lemma narrow k name args s values t g group :
  residual name (List.length args) = true ->
  call k name args s = Ok (values,t) ->
  Broken (heap s) (heap t) g group ->
  Two name args.
Proof.
  intros Kind Run [Small [Read Missing]]. unfold residual in Kind.
  apply orb_true_iff in Kind as [Rom|Ind].
  - apply andb_true_iff in Rom as [Name Len].
    destruct args as [|src [|extra rest]]; try discriminate Len.
    apply orb_true_iff in Name as [Ci|Cv].
    + left. split; [apply String.eqb_eq; exact Ci|]. exists src. reflexivity.
    + apply String.eqb_eq in Cv. subst name. exfalso. apply Missing.
      exact (decVG_ext _ _ _ _ (AguaLPendingRomCv.extension k src s values t Small Run) Read).
  - apply andb_true_iff in Ind as [Name Len].
    destruct args as [|a [|b [|c [|d [|extra rest]]]]]; try discriminate Len.
    right. split; [apply String.eqb_eq; exact Name|]. exists a,b,c,d. reflexivity.
Qed.

Definition Hit fuel g group :=
  exists k name args s values t, k < fuel /\ Two name args /\
    call k name args s = Ok (values,t) /\ Broken (heap s) (heap t) g group.

Lemma pin_hit fuel i m final g group :
  PinLoss fuel i m final g group -> Hit fuel g group.
Proof.
  intros (_ & _ & k & start & blocks & packed & table & ready & rom & pinned &
      Fuel & _ & _ & _ & _ & _ & _ & _ & Trace).
  destruct Trace as (slot & m1 & counts & m2 & reset & m3 & bases & m4 & values &
      _ & _ & _ & _ & _ & _ & Walk).
  destruct Walk as (budget & target & site & answers & after & _ & Bound & Size & Run & Read & Gone).
  exists budget,"rci_ci",[target],(boot site),answers,(boot after). split; [lia|].
  split; [left; split; [reflexivity|exists target; reflexivity]|].
  exact (conj Run (conj Size (conj Read Gone))).
Qed.

Lemma hit fuel i v s t g group :
  Cause fuel i v s t g group -> Hit fuel g group.
Proof.
  intros (k & guard & checked & middle & ready & returned & done &
    Fuel & _ & _ & _ & _ & _ & _ & Either).
  destruct Either as [Pin|(depth & dispatch & results & action & budget & start & replies & called &
    Level & _ & _ & Next & _ & _ & _ & _ & _ & _ & LocatedAt)].
  - destruct (pin_hit _ _ _ _ _ _ Pin) as (n & name & args & site & answers & last & Bound & Rest).
    exists n,name,args,site,answers,last. split; [lia|exact Rest].
  - destruct LocatedAt as (n & name & args & site & answers & last &
      Bound & Kind & Call & Loss & Trace).
    exists n,name,args,site,answers,last. split; [lia|].
    split; [exact (narrow n name args site answers last g group Kind Call Loss)|].
    exact (conj Call Loss).
Qed.

Theorem localize fuel i v s values t g group :
  PoolSmall (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "install_decl_step" [i;v] s = Ok (values,t) ->
  Reads (heap s) g group -> ~ Reads (heap t) g group ->
  pendCount (heap t) = pendCount (heap s) /\
  Cause fuel i v s t g group /\ Hit fuel g group.
Proof.
  intros Size Run Entry Missing.
  destruct (AguaLPendingWriters.localize _ _ _ _ _ _ _ _ Size Run Entry Missing) as [Same Why].
  exact (conj Same (conj Why (hit _ _ _ _ _ _ _ Why))).
Qed.

(** A reusable sufficient condition. The [Cause] theorem above allows
    a later proof to restrict attention to the actual reachable sites. *)
Theorem keeps lo hi acc m result final j g index v group :
  PoolSmall final ->
  (forall k name args s values t, Two name args -> PoolSmall (heap s) ->
    call k name args s = Ok (values,t) ->
    Reads (heap s) g group -> Reads (heap t) g group) ->
  Keeps lo hi acc m result final j g index v group.
Proof.
  intros Size Stable. apply AguaLPendingWriters.keeps; [exact Size|].
  intros n a fuel s values t Range Before Run After At StoredAt Small Same Read Why.
  destruct (hit _ _ _ _ _ _ _ Why) as (k & name & args & site & replies & last &
    Bound & Kind & Invoke & Room & Found & Missing).
  exact (Missing (Stable k name args site replies last Kind Room Invoke Found)).
Qed.
End AguaLPendingTwoCalls.
Print Assumptions AguaLPendingTwoCalls.localize.
Print Assumptions AguaLPendingTwoCalls.keeps.
