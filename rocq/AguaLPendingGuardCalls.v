(** Recover the staged guard calls and the exact return tests. In
    particular, a positive fast loose-bvar test at bound zero requires a
    zero bvar bound. Both recursive traversals start after their actual
    stamped memo clears. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaLArenaMemory
  AguaLArenaMemoLayout AguaLArenaMemoClearCode AguaLArenaMemoClearInvoke
  AguaLPendingValueCalls AguaCheckerSourceProgram AguaCheckerSourcePart000
  AguaCheckerSourcePart011 AguaCheckerSourcePart019 AguaCheckerSourcePart025
  AguaCheckerSourcePart029.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaLArenaMemory
  AguaLArenaMemoLayout AguaLArenaMemoClearCode AguaLArenaMemoClearInvoke
  AguaLPendingValueCalls.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingGuardCalls.

Definition params := MemoSchema 151 (W 152).
Definition consts := MemoSchema 155 (W 158).
Lemma params_clear : lookup AguaCheckerSourceProgram "apd_clear" = Some (exactMemoClear params).
Proof. change (lookup AguaCheckerSourceProgram "apd_clear" = Some AguaCheckerSourceFn0022).
  reflexivity. Qed.
Lemma consts_clear : lookup AguaCheckerSourceProgram "crm_clear" = Some (exactMemoClear consts).
Proof. change (lookup AguaCheckerSourceProgram "crm_clear" = Some AguaCheckerSourceFn0361).
  reflexivity. Qed.
Lemma params_code :
  lookup AguaCheckerSourceProgram "all_level_params_defined" = Some AguaCheckerSourceFn0016.
Proof. reflexivity. Qed.
Lemma consts_code :
  lookup AguaCheckerSourceProgram "consts_resolve_ffast" = Some AguaCheckerSourceFn0357.
Proof. reflexivity. Qed.
Lemma lps_code : lookup AguaCheckerSourceProgram "cv_lps" = Some AguaCheckerSourceFn0377.
Proof. reflexivity. Qed.
Lemma free_code : lookup AguaCheckerSourceProgram "has_fvar_fast" = Some AguaCheckerSourceFn0618.
Proof. reflexivity. Qed.
Lemma bound_code :
  lookup AguaCheckerSourceProgram "loose_bvars_bounded_fast" = Some AguaCheckerSourceFn0937.
Proof. reflexivity. Qed.
Lemma install_code :
  lookup AguaCheckerSourceProgram "install_value_guards" = Some AguaCheckerSourceFn0807.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram W U add ld64 invoke run X64Words.eqb memoClearMemory.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs evalBin bind setLocs setLoc setHeap
    locals localsInit nth Nat.eqb hd tl heap negb] in H.

Definition Cleared schema m :=
  X64Words.eqb (add (readWord m (tier0 1) (memoControl schema)) (W 2)) (W 0) = false /\
  bound (memoControl schema) (words m (tier0 1)) = true /\
  bound (add (memoControl schema) (W 1)) (words m (tier0 1)) = true.
Lemma clear_call name schema k m values next :
  lookup AguaCheckerSourceProgram name = Some (exactMemoClear schema) ->
  run AguaCheckerSourceProgram k name [] m = Ok (values,next) ->
  next = memoClearMemory schema m /\ Cleared schema m.
Proof.
  intros Lookup Call.
  destruct (memo_clear_invoke _ _ _ _ _ _ _ Lookup (from_run _ _ _ _ _ _ Call))
    as (_ & Final & Guard).
  apply (f_equal heap) in Final. exact (conj Final Guard).
Qed.

Definition Params k off len e m next :=
  Cleared params m /\ exists answers,
    run AguaCheckerSourceProgram k "alpd_go" [off;len;W 4000000000;e]
      (memoClearMemory params m) = Ok (answers,next) /\ head_word answers <> W 0.
Definition Constants k v e m next :=
  Cleared consts m /\ exists answers,
    run AguaCheckerSourceProgram k "crf_go" [v;W 4000000000;e]
      (memoClearMemory consts m) = Ok (answers,next) /\ head_word answers <> W 0.

Lemma levels k off len e m replies next :
  run AguaCheckerSourceProgram (Datatypes.S k) "all_level_params_defined"
    [off;len;e] m = Ok (replies,next) ->
  head_word replies <> W 0 -> Params k off len e m next.
Proof.
  intros Call Yes.
  destruct (@invoke_body _ _ _ _ _ _ _ _ params_code (from_run _ _ _ _ _ _ Call))
    as (sig & last & Body & Values & Final).
  rewrite exec_unroll in Body. cbn [body AguaCheckerSourceFn0016] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run AguaCheckerSourceProgram k "apd_clear" [] m) as [[r start]|err]
    eqn:Reset; reduce_body Body; [|discriminate].
  destruct (clear_call _ _ _ _ _ _ params_clear Reset) as [Same Epoch]. subst start.
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "alpd_go" [off;len;W 4000000000;e]
    (memoClearMemory params m)) as [[answers after]|err] eqn:Run;
    reduce_body Body; [|discriminate].
  injection Body as Signal Last. subst sig last replies.
  change (State next (localsInit []) = State after (localsInit [])) in Final.
  injection Final as Same. subst next.
  split; [exact Epoch|]. exists answers. exact (conj Run Yes).
Qed.

Lemma resolution k v e m replies next :
  run AguaCheckerSourceProgram (Datatypes.S k) "consts_resolve_ffast"
    [v;e] m = Ok (replies,next) ->
  head_word replies <> W 0 -> Constants k v e m next.
Proof.
  intros Call Yes.
  destruct (@invoke_body _ _ _ _ _ _ _ _ consts_code (from_run _ _ _ _ _ _ Call))
    as (sig & last & Body & Values & Final).
  rewrite exec_unroll in Body. cbn [body AguaCheckerSourceFn0357] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run AguaCheckerSourceProgram k "crm_clear" [] m) as [[r start]|err]
    eqn:Reset; reduce_body Body; [|discriminate].
  destruct (clear_call _ _ _ _ _ _ consts_clear Reset) as [Same Epoch]. subst start.
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "crf_go" [v;W 4000000000;e]
    (memoClearMemory consts m)) as [[answers after]|err] eqn:Run;
    reduce_body Body; [|discriminate].
  injection Body as Signal Last. subst sig last replies.
  change (State next (localsInit []) = State after (localsInit [])) in Final.
  injection Final as Same. subst next.
  split; [exact Epoch|]. exists answers. exact (conj Run Yes).
Qed.

Definition Slice k hdr m off len next :=
  exists source count answers,
    ld64 m (tier0 136) (add hdr (W 1)) = Ok source /\
    ld64 m (tier0 136) (add hdr (W 2)) = Ok count /\
    run AguaCheckerSourceProgram k "er_to_iw" [source;count] m = Ok (answers,next) /\
    off = head_word answers /\ len = head_word (tl answers).
Definition Loose k e m next :=
  exists answers, run AguaCheckerSourceProgram k "bvar_b" [W 4000000000;e]
    m = Ok (answers,next) /\ head_word answers = W 0.
Definition Free k e m next :=
  exists answers, run AguaCheckerSourceProgram k "ab_fvb" [e;W 4000000000]
    m = Ok (answers,next) /\ head_word answers = W 0.

Lemma slice fuel hdr m replies next :
  run AguaCheckerSourceProgram fuel "cv_lps" [hdr] m = Ok (replies,next) ->
  exists k, fuel = Datatypes.S k /\ Slice k hdr m (head_word replies) (head_word (tl replies)) next.
Proof.
  intro Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ lps_code (from_run _ _ _ _ _ _ Call))
    as (sig & last & Body & Values & Final).
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Body.
  cbn [body AguaCheckerSourceFn0377] in Body. reduce_body Body.
  destruct (ld64 m (tier0 136) (add hdr (W 1))) as [source|err] eqn:Source;
    reduce_body Body; [|discriminate].
  destruct (ld64 m (tier0 136) (add hdr (W 2))) as [count|err] eqn:Count;
    reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run AguaCheckerSourceProgram k "er_to_iw" [source;count] m) as [[answers after]|err]
    eqn:Run; reduce_body Body; [|discriminate].
  injection Body as Signal Last. subst sig last replies.
  change (State next (localsInit []) = State after (localsInit [])) in Final.
  injection Final as Same. subst next.
  exists k. split; [reflexivity|]. exists source,count,answers.
  exact (conj Source (conj Count (conj Run (conj eq_refl eq_refl)))).
Qed.

Lemma loose k e m replies next :
  run AguaCheckerSourceProgram (Datatypes.S k) "loose_bvars_bounded_fast"
    [W 4000000000;W 0;e] m = Ok (replies,next) ->
  head_word replies <> W 0 -> Loose k e m next.
Proof.
  intros Call Yes.
  destruct (@invoke_body _ _ _ _ _ _ _ _ bound_code (from_run _ _ _ _ _ _ Call))
    as (sig & last & Body & Values & Final).
  rewrite exec_unroll in Body. cbn [body AguaCheckerSourceFn0937] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run AguaCheckerSourceProgram k "bvar_b" [W 4000000000;e] m)
    as [[answers after]|err] eqn:Run; reduce_body Body; [|discriminate].
  injection Body as Signal Last. subst sig last replies.
  change (State next (localsInit []) = State after (localsInit [])) in Final.
  injection Final as Same. subst next.
  exists answers. split; [exact Run|].
  change ((if Z.leb (U (head_word answers)) (U (W 0)) then W 1 else W 0) <> W 0) in Yes.
  destruct (Z.leb (U (head_word answers)) (U (W 0))) eqn:Small; [|exfalso; apply Yes; reflexivity].
  apply Z.leb_le in Small. apply U_injective. pose proof (U_range (head_word answers)).
  rewrite U_W in Small |- *. change (0 mod wordModulus)%Z with 0%Z in Small |- *. lia.
Qed.

Lemma free k e m replies next :
  run AguaCheckerSourceProgram (Datatypes.S k) "has_fvar_fast"
    [W 4000000000;e] m = Ok (replies,next) ->
  head_word replies = W 0 -> Free k e m next.
Proof.
  intros Call No.
  destruct (@invoke_body _ _ _ _ _ _ _ _ free_code (from_run _ _ _ _ _ _ Call))
    as (sig & last & Body & Values & Final).
  rewrite exec_unroll in Body. cbn [body AguaCheckerSourceFn0618] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run AguaCheckerSourceProgram k "ab_fvb" [e;W 4000000000] m)
    as [[answers after]|err] eqn:Run; reduce_body Body; [|discriminate].
  injection Body as Signal Last. subst sig last replies.
  change (State next (localsInit []) = State after (localsInit [])) in Final.
  injection Final as Same. subst next.
  exists answers. split; [exact Run|].
  change ((if negb (X64Words.eqb (head_word answers) (W 0)) then W 1 else W 0) = W 0) in No.
  destruct (X64Words.eqb (head_word answers) (W 0)) eqn:Zero.
  - apply X64Words.eqb_spec. exact Zero.
  - change (W 1 = W 0) in No. apply (f_equal U) in No. rewrite !U_W in No. discriminate.
Qed.

Definition Calls k v hdr e m next :=
  exists off len loaded bounded checked validated,
    Slice k hdr m off len loaded /\
    Loose k e loaded bounded /\ Free k e bounded checked /\
    Params k off len e checked validated /\ Constants k v e validated next.

Theorem install fuel v hdr e m replies next :
  run AguaCheckerSourceProgram fuel "install_value_guards" [v;hdr;e] m = Ok (replies,next) ->
  replies = [W 0] /\ exists k, fuel = Datatypes.S (Datatypes.S k) /\ Calls k v hdr e m next.
Proof.
  intro Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ install_code (from_run _ _ _ _ _ _ Call))
    as (sig & last & Body & Values & Final).
  destruct fuel as [|n]; [discriminate|]. rewrite exec_unroll in Body.
  cbn [body AguaCheckerSourceFn0807] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run AguaCheckerSourceProgram n "cv_lps" [hdr] m) as [[lps loaded]|err]
    eqn:Lps; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram n "loose_bvars_bounded_fast" [W 4000000000;W 0;e]
    loaded) as [[bounds bounded]|err] eqn:Bound; reduce_body Body; [|discriminate].
  destruct (X64Words.eqb (hd (W 0) bounds) (W 0)) eqn:Within; reduce_body Body; [discriminate|].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram n "has_fvar_fast" [W 4000000000;e] bounded)
    as [[fvars checked]|err] eqn:Fvars; reduce_body Body; [|discriminate].
  destruct (X64Words.eqb (hd (W 0) fvars) (W 0)) eqn:Closed; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram n "all_level_params_defined"
    [hd (W 0) lps;hd (W 0) (tl lps);e] checked) as [[declared validated]|err]
    eqn:Decl; reduce_body Body; [|discriminate].
  destruct (X64Words.eqb (hd (W 0) declared) (W 0)) eqn:Defined; reduce_body Body; [discriminate|].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram n "consts_resolve_ffast" [v;e] validated)
    as [[resolved done]|err] eqn:Resolve; reduce_body Body; [|discriminate].
  destruct (X64Words.eqb (hd (W 0) resolved) (W 0)) eqn:Found; reduce_body Body.
  { rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram n "unresolved_consts_error" [v;e;W 1] done)
      as [[bad stopped]|err]; reduce_body Body; discriminate. }
  injection Body as Signal Last. subst sig last replies.
  change (State next (localsInit []) = State done (localsInit [])) in Final.
  injection Final as Same. subst next.
  destruct (slice _ _ _ _ _ Lps) as (k & Fuel & Copy). subst n.
  split; [reflexivity|]. exists k. split; [reflexivity|].
  exists (head_word lps),(head_word (tl lps)),loaded,bounded,checked,validated.
  split; [exact Copy|].
  split; [exact (loose k _ _ _ _ Bound (proj1 (X64Words.eqb_false _ _) Within))|].
  split; [exact (free k _ _ _ _ Fvars (proj1 (X64Words.eqb_spec _ _) Closed))|].
  split; [exact (levels k _ _ _ _ _ _ Decl (proj1 (X64Words.eqb_false _ _) Defined))|].
  exact (resolution k _ _ _ _ _ Resolve (proj1 (X64Words.eqb_false _ _) Found)).
Qed.
End AguaLPendingGuardCalls.
Print Assumptions AguaLPendingGuardCalls.levels.
Print Assumptions AguaLPendingGuardCalls.resolution.
Print Assumptions AguaLPendingGuardCalls.install.
