(** Connect the slot-specific suffix argument to the two execution
    analyses. Only nonappending declarations appear in the remaining
    obligations. The pin branch identifies a concrete rci_ci call.
    The immediate branch identifies rci_ci, rom_cv or check_ind_decl. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLEnvRec AguaLErecAllocMeaning
  AguaLPendingDecode AguaLPendingOriginStep AguaLPendingLoss AguaLPendingSuffix
  AguaLPendingPinRom AguaLPendingAppending AguaLPendingDeclPath
  AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLEnvRec AguaLErecAllocMeaning
  AguaLPendingDecode AguaLPendingOriginStep AguaLPendingLoss AguaLPendingSuffix
  AguaLPendingPinRom AguaLPendingAppending AguaLPendingDeclPath.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingWriters.
Local Opaque AguaCheckerSourceProgram invoke exec W U decVG.

Definition Cause fuel i v s t g group :=
  exists k guard checked middle ready returned done,
    fuel = Datatypes.S k /\ heap guard = heap s /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "and_pin_ok" [i] guard = Ok (checked,middle) /\
    hd (W 0) checked <> W 0 /\ heap ready = heap middle /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "install_step" [i;v] ready = Ok (returned,done) /\ heap t = heap done /\
    (PinLoss k i (heap guard) (heap middle) g group \/
     (exists depth dispatch results action budget start replies called,
        k = Datatypes.S depth /\ erecP (heap dispatch) = erecP (heap middle) /\
        invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram depth)
          "install_step_go" [i;v] dispatch = Ok (results,action) /\
        depth = Datatypes.S budget /\ erecP (heap start) = erecP (heap middle) /\
        PoolSmall (heap start) /\
        invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram budget)
          "check_decl" [i;v] start = Ok (replies,called) /\
        results = [hd (W 0) replies;W 0;W 0] /\ heap action = heap called /\
        ArrExt (erecP (heap called)) (erecP (heap t)) /\
        Located budget "check_decl" [i;v] start replies called g group)).

Theorem localize fuel i v s values t g group :
  PoolSmall (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "install_decl_step" [i;v] s = Ok (values,t) ->
  Reads (heap s) g group -> ~ Reads (heap t) g group ->
  pendCount (heap t) = pendCount (heap s) /\ Cause fuel i v s t g group.
Proof.
  intros Size Call Entry Missing. split.
  - destruct (Nat.eq_dec (pendCount (heap t)) (pendCount (heap s))) as [Eq|Ne]; [exact Eq|].
    exfalso. exact (Missing (decVG_ext _ _ _ _ (appending _ _ _ _ _ _ Size Call Ne) Entry)).
  - destruct (lost _ _ _ _ _ _ _ _ Size Call Entry Missing)
      as (k & guard & checked & middle & ready & returned & done &
          Fuel & Start & Guard & Passed & Mid & Install & Final & Branch).
    exists k,guard,checked,middle,ready,returned,done.
    split; [exact Fuel|]. split; [exact Start|]. split; [exact Guard|]. split; [exact Passed|].
    split; [exact Mid|]. split; [exact Install|]. split; [exact Final|].
    destruct Branch as [[Read Gone]|(depth & dispatch & results & action & budget & start &
      replies & called & Level & Frame & Go & Depth & Same & Small & Check & Return & Out &
      More & Read & Gone)].
    + left. rewrite <- Start in Size.
      exact (pin_loss k i guard checked middle g group Size Guard Read Gone).
    + right. exists depth,dispatch,results,action,budget,start,replies,called.
      split; [exact Level|]. split; [exact Frame|]. split; [exact Go|]. split; [exact Depth|].
      split; [exact Same|]. split; [exact Small|]. split; [exact Check|].
      split; [exact Return|]. split; [exact Out|]. split; [exact More|].
      exact (check_loss budget i v start replies called g group Small Check Read Gone).
Qed.

Definition NoLoss lo hi acc m result final j g index v group :=
  forall n a fuel s values t,
    lo <= n < hi ->
    steps lo n acc m a (heap s) ->
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
      "install_decl_step" [W (Z.of_nat n);a] s = Ok (values,t) ->
    steps (Datatypes.S n) hi (hd (W 0) values) (heap t) result final ->
    j < pendCount (heap s) -> Stored (heap s) j g index v ->
    PoolSmall (heap s) -> pendCount (heap t) = pendCount (heap s) ->
    Reads (heap s) g group -> ~ Cause fuel (W (Z.of_nat n)) a s t g group.

Theorem keeps lo hi acc m result final j g index v group :
  PoolSmall final ->
  NoLoss lo hi acc m result final j g index v group ->
  Keeps lo hi acc m result final j g index v group.
Proof.
  intros Size Safe. apply unchanged_cases; [exact Size|].
  intros n a fuel s values t Range Before Call After At Entry Small Same Decode.
  destruct (reads_dec (heap t) g group) as [Good|Missing]; [exact Good|].
  exfalso. apply (Safe n a fuel s values t Range Before Call After At Entry Small Same Decode).
  exact (proj2 (localize _ _ _ _ _ _ _ _ Small Call Decode Missing)).
Qed.

End AguaLPendingWriters.
Print Assumptions AguaLPendingWriters.localize.
Print Assumptions AguaLPendingWriters.keeps.
