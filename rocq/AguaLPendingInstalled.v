(** Remove the assumed input decode of promote_vg for an actual
    deferred installation. The installed record is already in EREC.
    Keep the new pointer from the pend_push call. The new record
    requires only the explicit bounds on promoted handle words. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLErecAllocMeaning
  AguaLErecInitializedPool AguaLEnvRec AguaLEnvRecReadback AguaLEnvInstallValue
  AguaLEnvPromoteVg AguaLEnvPromoteNew AguaLInstallDeferred AguaLPendingPool
  AguaLPendingAppend AguaLPendingSome AguaLPendingSomeFrame AguaLPendingDecode
  AguaLPendingPromoted AguaLPendingOriginStep AguaCheckerSourceProgram
  AguaLInstallDataFrame AguaLFrontIdGet AguaLErecCiWrites.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLErecAllocMeaning
  AguaLErecInitializedPool AguaLEnvRec AguaLEnvInstallValue AguaLEnvPromoteVg
  AguaLPendingAppend AguaLPendingSome AguaLPendingSomeFrame AguaLPendingDecode
  AguaLPendingOriginStep.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingInstalled.

Local Opaque AguaCheckerSourceProgram W U exec invoke readWord decVG.

Definition Promotion i v next src initial final dst old :=
  exists fuel before pointers promoted pushed c x ws,
    decVG (erecP initial) (Z.to_nat (U src)) = Some old /\
    erecP (heap before) = erecP initial /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
      "promote_vg" [src;next] before = Ok (pointers,promoted) /\
    dst = hd (W 0) pointers /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
      "pend_push" [dst;i;v] (setLocs promoted [8%nat] pointers) = Ok ([W 0],pushed) /\
    heap pushed = pendPushMem (heap promoted) dst i v /\
    ReturnedWords fuel src (heap before) old c x ws /\
    ArrExt (erecP initial) (erecP (heap promoted)) /\
    ArrExt (erecP (heap promoted)) (erecP final) /\
    (Fits c x ws -> decVG (erecP final) (Z.to_nat (U dst)) =
       Some (AguaLPendingPromoted.group old c x ws)).

Lemma issued k i v next nt src s returns done dst old :
  PoolSmall (heap s) ->
  Issued k i v next nt src s returns done dst ->
  decVG (erecP (heap s)) (Z.to_nat (U src)) = Some old ->
  Promotion i v next src (heap s) (heap done) dst old.
Proof.
  intros Small (fuel & tables & grown & ptrs & promoted & pushed & copies & copied &
    drops & dropped & _ & _ & Table & Promote & Dst & _ & Push & Memory & Copy &
    Drop & Final) Input.
  assert (Start : heap (afterGrowth (heap s) i v next nt src) = heap s).
  { unfold afterGrowth. destruct (U v <=? U next); reflexivity. }
  set (before := setLocs grown [6%nat] tables) in *.
  assert (Size : PoolSmall (heap before)).
  { change (PoolSmall (heap grown)). eapply call_pool; [exact Table|].
    rewrite Start. exact Small. }
  assert (Frame : erecP (heap before) = erecP (heap s)).
  { change (erecP (heap grown) = erecP (heap s)).
    rewrite (table_pool _ _ _ _ _ Table), Start. reflexivity. }
  pose proof Input as Read. rewrite <- Frame in Read.
  destruct (decoded_words _ _ _ _ _ _ _ Size Read Promote)
    as [Extend (c & x & ws & Words & Decode)].
  pose proof (call_pool _ _ _ _ _ _ _ Promote Size) as A.
  pose proof (call_pool _ _ _ _ _ _ _ Push A) as B.
  pose proof (AguaLEnvPromoteNew.promote_new fuel (growth v next) (hd (W 0) tables)
    next (W 0) (setLocs pushed [7%nat] [W 0]) copies copied B Copy) as More.
  pose proof (AguaLPendingPool.pool _ _ _ _ _ _ drop_allowed Drop) as Keep.
  cbn [setLocs setLoc heap] in More, Keep.
  change (ArrExt (erecP (heap before)) (erecP (heap promoted))) in Extend.
  change (ArrExt (erecP (heap pushed)) (erecP (heap copied))) in More.
  rewrite Frame in Extend. rewrite Memory, active_pool in More.
  assert (After : ArrExt (erecP (heap promoted)) (erecP (heap done))).
  { rewrite Final, Keep. exact More. }
  exists fuel,before,ptrs,promoted,pushed,c,x,ws.
  split; [exact Input|]. split; [exact Frame|]. split; [exact Promote|].
  split; [exact Dst|]. split; [exact Push|]. split; [exact Memory|].
  split; [exact Words|]. split; [exact Extend|]. split; [exact After|].
  intro Fit. rewrite Dst. eapply decVG_ext; [exact After|exact (Decode Fit)].
Qed.

(** The group is decoded using the declaration and DLP vector before
    the fold. Keep the literal loads and their actual reset heap too. *)
Definition Decoded prepared i v m g :=
  exists fuel s results action k rv reset tag raw ci code vk start next src called,
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
      "install_step_go" [i;v] s = Ok (results,action) /\
    fuel = Datatypes.S k /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "iw_reset" [] (State (heap s) (localsInit [i;v])) = Ok (rv,reset) /\
    ld64 (heap reset) (tier0 67) (add (W 1) (mul (W 8) i)) = Ok tag /\
    ld64 (heap reset) (tier0 67) (add (W 2) (mul (W 8) i)) = Ok raw /\
    AguaLInstallDeferred.Tagged tag ci code vk /\ heap start = heap reset /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "install_value" [i;v;ci;code] start = Ok ([next;src],called) /\
    results = [next;W 1;src] /\ heap action = heap called /\
    AguaLInstallDataFrame.Frame prepared (heap reset) /\
    tag = AguaLErecCiWrites.declWord prepared i 1 /\
    raw = AguaLErecCiWrites.declWord prepared i 2 /\
    Promotion i v next src (heap action) m g (installedGroup prepared i vk).

Theorem deferred prepared fuel i v s values last g :
  AguaLInstallDataFrame.Frame prepared (heap s) ->
  PoolSmall (heap s) -> Deferred fuel i v s values last g ->
  Decoded prepared i v (heap last) g.
Proof.
  intros Frame Small (budget & guard & checked & middle & ready & returned & done &
     _ & Start & Guard & _ & Ready & _ & _ & Final & _ &
     k & counts & counted & flushes & flushed & scratch & opened & results &
     action & replies & finish & _ & Count & Flush & Scratch & Go & _ & _ &
     Finish & Flag & _ & IssuedAt).
  rewrite <- Start in Small.
  pose proof (call_pool _ _ _ _ _ _ _ Guard Small) as First.
  rewrite <- Ready in First.
  pose proof (call_pool _ _ _ _ _ _ _ Count First) as Second.
  pose proof (call_pool _ _ _ _ _ _ _ Flush Second) as Third.
  pose proof (call_pool _ _ _ _ _ _ _ Scratch Third) as Fourth.
  pose proof (call_pool _ _ _ _ _ _ _ Go Fourth) as Fifth.
  destruct (AguaLInstallDeferred.installed k i v
    (setLocs opened [6%nat] scratch) results action Fourth Go Flag)
    as (j & rv & reset & tag & raw & ci & code & vk & start & next & src & called &
        Budget & Reset & Tag & Raw & Kind & _ & Same & Install & Result & Last & Read).
  assert (FirstRow : AguaLInstallDataFrame.Frame prepared (heap guard))
    by (rewrite Start; exact Frame).
  assert (SecondRow : AguaLInstallDataFrame.Frame prepared (heap ready)).
  { rewrite Ready. exact (AguaLInstallDataFrame.trans _ _ _ FirstRow
      (AguaLInstallDataFrame.preserved _ "and_pin_ok" _ _ _ _ eq_refl Guard)). }
  assert (Rows : AguaLInstallDataFrame.Frame prepared (heap reset)).
  { exact (AguaLInstallDataFrame.trans _ _ _
      (AguaLInstallDataFrame.trans _ _ _
        (AguaLInstallDataFrame.trans _ _ _
          (AguaLInstallDataFrame.trans _ _ _ SecondRow
            (AguaLInstallDataFrame.preserved _ "tbl_cnt" _ _ _ _ eq_refl Count))
          (AguaLInstallDataFrame.preserved _ "flush_caches" _ _ _ _ eq_refl Flush))
        (AguaLInstallDataFrame.preserved _ "scratch_enter" _ _ _ _ eq_refl Scratch))
      (AguaLInstallDataFrame.preserved _ "iw_reset" _ _ _ _ eq_refl Reset)). }
  rewrite Same in Read. rewrite Result in IssuedAt. cbn [tl hd] in IssuedAt.
  pose proof (issued k i v next (hd (W 0) counts) src
    (setLocs action [3%nat;4%nat;5%nat] [next;W 1;src]) replies finish g
    (installedGroup (heap reset) i vk) Fifth IssuedAt Read) as Promoted.
  exists k,(setLocs opened [6%nat] scratch),results,action,j,rv,reset,tag,raw,ci,code,
    vk,start,next,src,called.
  split; [exact Go|]. split; [exact Budget|]. split; [exact Reset|]. split; [exact Tag|].
  split; [exact Raw|]. split; [exact Kind|]. split; [exact Same|]. split; [exact Install|].
  split; [exact Result|]. split; [exact Last|]. split; [exact Rows|].
  split.
  - rewrite <- (AguaLInstallDataFrame.decl _ _ i 1 Rows).
    exact (eq_sym (AguaLFrontIdGet.front_id_ld64 _ _ _ _ Tag)).
  - split.
    + rewrite <- (AguaLInstallDataFrame.decl _ _ i 2 Rows).
      exact (eq_sym (AguaLFrontIdGet.front_id_ld64 _ _ _ _ Raw)).
    + rewrite Final, Finish, <- (AguaLInstallDataFrame.group _ _ i vk Rows). exact Promoted.
Qed.

End AguaLPendingInstalled.
Print Assumptions AguaLPendingInstalled.deferred.
