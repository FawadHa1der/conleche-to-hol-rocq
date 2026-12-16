(** A successful literal and_pin_ok invocation preserves every earlier
    decoded group. Any loss under the nonappending declaration branch
    must then pass through an actual child check_ind_decl invocation.
    Keep the entire root-to-child witness available for later proofs. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLEnvRec AguaLErecAllocMeaning
  AguaLPendingDecode AguaLPendingOriginStep AguaLPendingLoss AguaLPendingSuffix
  AguaLPendingDeclSafe AguaLPendingDeclPath AguaLPendingPinRom AguaLPendingWriters
  AguaLPendingRomCi AguaLPendingTwoCalls AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLEnvRec AguaLErecAllocMeaning
  AguaLPendingDecode AguaLPendingOriginStep AguaLPendingLoss AguaLPendingSuffix
  AguaLPendingDeclSafe AguaLPendingDeclPath AguaLPendingPinRom AguaLPendingWriters.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingIndResidual.
Local Opaque AguaCheckerSourceProgram invoke exec U W decVG.

Lemma no_pin_loss fuel i m final g group :
  ~ PinLoss fuel i m final g group.
Proof.
  intros (_ & _ & k & start & blocks & packed & table & ready & rom & pinned &
      Fuel & _ & _ & _ & _ & _ & _ & _ & Trace).
  destruct Trace as (slot & m1 & counts & m2 & reset & m3 & bases & m4 & values &
      _ & _ & _ & _ & _ & _ & Walk).
  destruct Walk as (budget & target & site & answers & after & _ & Bound & Size & Run & Read & Gone).
  apply Gone.
  exact (decVG_ext _ _ _ _ (AguaLPendingRomCi.extension budget target
    (boot site) answers (boot after) Size Run) Read).
Qed.

Theorem pin_kept fuel i s values t g group :
  PoolSmall (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "and_pin_ok" [i] s = Ok (values,t) ->
  Reads (heap s) g group -> Reads (heap t) g group.
Proof.
  intros Size Run Read. destruct (reads_dec (heap t) g group) as [Good|Missing]; [exact Good|].
  exfalso. exact (no_pin_loss _ _ _ _ _ _ (pin_loss _ _ _ _ _ _ _ Size Run Read Missing)).
Qed.

Definition IndPath fuel i v s t g group :=
  exists k guard checked middle ready returned done
    depth dispatch results action budget start replies called
    n a b c d first answer last,
    fuel = Datatypes.S k /\ heap guard = heap s /\
    call k "and_pin_ok" [i] guard = Ok (checked,middle) /\
    hd (W 0) checked <> W 0 /\ heap ready = heap middle /\
    call k "install_step" [i;v] ready = Ok (returned,done) /\ heap t = heap done /\
    k = Datatypes.S depth /\ erecP (heap dispatch) = erecP (heap middle) /\
    call depth "install_step_go" [i;v] dispatch = Ok (results,action) /\
    depth = Datatypes.S budget /\ erecP (heap start) = erecP (heap middle) /\
    PoolSmall (heap start) /\
    call budget "check_decl" [i;v] start = Ok (replies,called) /\
    results = [hd (W 0) replies;W 0;W 0] /\ heap action = heap called /\
    ArrExt (erecP (heap called)) (erecP (heap t)) /\
    n <= budget /\ call n "check_ind_decl" [a;b;c;d] first = Ok (answer,last) /\
    Broken (heap first) (heap last) g group /\
    Path g group budget "check_decl" [i;v] start replies called
      n "check_ind_decl" [a;b;c;d] first answer last.

Lemma path fuel i v s t g group :
  Cause fuel i v s t g group -> IndPath fuel i v s t g group.
Proof.
  intros (k & guard & checked & middle & ready & returned & done &
    Fuel & Entry & Guard & Test & Prep & Install & Out & Either).
  destruct Either as [Pin|(depth & dispatch & results & action & budget & start & replies & called &
    Level & Frame & Go & Next & Same & Size & Checked & Return & EndState & Ext & LocatedAt)].
  - exfalso. exact (no_pin_loss _ _ _ _ _ _ Pin).
  - destruct LocatedAt as (n & name & args & first & answer & last & Bound & Kind & Run & Loss & Trace).
    destruct (AguaLPendingTwoCalls.narrow n name args first answer last g group Kind Run Loss)
      as [[Name [src Args]]|[Name (a & b & c & d & Args)]]; subst name args.
    + destruct Loss as [Small [Read Missing]]. exfalso. apply Missing.
      exact (decVG_ext _ _ _ _ (AguaLPendingRomCi.extension n src first answer last Small Run) Read).
    + exists k,guard,checked,middle,ready,returned,done,depth,dispatch,results,action,
        budget,start,replies,called,n,a,b,c,d,first,answer,last.
      split; [exact Fuel|]. split; [exact Entry|]. split; [exact Guard|]. split; [exact Test|].
      split; [exact Prep|]. split; [exact Install|]. split; [exact Out|]. split; [exact Level|].
      split; [exact Frame|]. split; [exact Go|]. split; [exact Next|]. split; [exact Same|].
      split; [exact Size|]. split; [exact Checked|]. split; [exact Return|]. split; [exact EndState|].
      split; [exact Ext|]. split; [exact Bound|]. split; [exact Run|]. exact (conj Loss Trace).
Qed.

Theorem localize fuel i v s values t g group :
  PoolSmall (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "install_decl_step" [i;v] s = Ok (values,t) ->
  Reads (heap s) g group -> ~ Reads (heap t) g group ->
  pendCount (heap t) = pendCount (heap s) /\ IndPath fuel i v s t g group.
Proof.
  intros Size Run Read Missing.
  destruct (AguaLPendingWriters.localize _ _ _ _ _ _ _ _ Size Run Read Missing) as [Same Why].
  exact (conj Same (path _ _ _ _ _ _ _ Why)).
Qed.

Theorem keeps lo hi acc m result final j g index v group :
  PoolSmall final ->
  (forall k a b c d s values t, PoolSmall (heap s) ->
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "check_ind_decl" [a;b;c;d] s = Ok (values,t) ->
    Reads (heap s) g group -> Reads (heap t) g group) ->
  Keeps lo hi acc m result final j g index v group.
Proof.
  intros Size Stable. apply AguaLPendingTwoCalls.keeps; [exact Size|].
  intros k name args site replies done Kind Small Run Read.
  destruct Kind as [[Name [src Args]]|[Name (a & b & c & d & Args)]]; subst name args.
  - exact (decVG_ext _ _ _ _ (AguaLPendingRomCi.extension k src site replies done Small Run) Read).
  - exact (Stable k a b c d site replies done Small Run Read).
Qed.
End AguaLPendingIndResidual.
Print Assumptions AguaLPendingIndResidual.pin_kept.
Print Assumptions AguaLPendingIndResidual.localize.
Print Assumptions AguaLPendingIndResidual.keeps.
