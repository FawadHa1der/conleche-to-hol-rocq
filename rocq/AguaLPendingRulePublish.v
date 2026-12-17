(** Direct publication in loaded workers. The scope records local
    argument obligations for value checks and all non-basis pushes.
    Reaching a call requires only the preceding normal prefix.
    No postcondition on the rest of the caller is assumed. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLArenaWriteRecordValue AguaLArenaPoolReadback AguaLFrontIdGet
  AguaLArenaPromotionList AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLEnvRecReadback AguaLEnvPromoteCv AguaLEnvPromoteKeep AguaLErecStoredFields
  AguaLPendingRuleStartFill AguaLPendingRuleHistories AguaLPendingRuleRecursor
  AguaLPendingRuleCopies AguaLPendingRuleBanks AguaLPendingBasisWidth
  AguaLPendingBlockRecord AguaLPendingDeclSafe AguaLPendingRuleDeclKeep
  AguaLPendingRuleStored AguaLPendingRuleHeaders AguaLInlineBody
  AguaLBce AguaLBceFacts AguaLBcePostContract AguaLBcePost
  AguaLPendingPinReadLevel AguaLPendingTempListScratchIwParam
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingBlockTemps AguaLPendingBlockPush AguaLPendingImmediatePush AguaLPendingAxiomWidth
  AguaCheckerSourcePart006 AguaCheckerSourcePart007 AguaCheckerSourcePart008
  AguaCheckerSourcePart010 AguaCheckerSourcePart025.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLArenaWriteRecordValue AguaLArenaPoolReadback AguaLFrontIdGet
  AguaLArenaPromotionList AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLEnvPromoteCv AguaLEnvPromoteKeep AguaLPendingRuleHistoryWindow
  AguaLBceFacts AguaLBcePostContract AguaLBcePost
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRulePublish.
Local Notation P := AguaCheckerSourceProgram.

Lemma decl_thm_code : lookup P "check_decl_thm" = Some AguaCheckerSourceFn0215.
Proof. reflexivity. Qed.
Lemma thm_code : lookup P "check_thm_val" = Some AguaCheckerSourceFn0241.
Proof. reflexivity. Qed.
Lemma install_code : lookup P "install_value" = Some AguaCheckerSourceFn0806.
Proof. reflexivity. Qed.

Definition value_check f := existsb (String.eqb f)
  ["check_defn_val";"check_opaque_val";"check_thm_val"].
Definition need owner f := value_check f ||
  (String.eqb f "env_push" && negb (String.eqb owner "install_basis_decl")).
Definition kind (es : list expr) :=
  match es with
  | _::_::Const tag::_ => negb (X64Words.eqb tag (W 5))
  | _ => false
  end.
Definition guarded f es :=
  ((negb (String.eqb f "install_value") || kind es) &&
   (negb (String.eqb f "cons_block_recs_push") || Nat.eqb (List.length es) 6)) &&
  (negb (String.eqb f "env_push") || Nat.eqb (List.length es) 2).
Fixpoint quiet owner c :=
  match c with
  | Seq a b | Ite _ a b => quiet owner a && quiet owner b
  | While _ a => quiet owner a
  | Call _ f es => guarded f es && negb (need owner f)
  | _ => true
  end.
Definition owners :=
  ["check_decl_axiom";"check_decl_defn";"check_decl_opaque";"check_decl_thm";
   "check_defn_val";"check_opaque_val";"check_thm_val";"install_value";
   "class_fe_r_go";"cons_block_inds";"cons_sum_ctors";"cons_block_recs_push"].
Definition policy (p : program) := forallb
  (fun e => existsb (String.eqb (fst e)) owners || quiet (fst e) (body (snd e))) p.
Lemma closed : policy P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma found p : policy p = true ->
  forall owner fd, lookup p owner = Some fd ->
    In owner owners \/ quiet owner (body fd) = true.
Proof.
  induction p as [|[f code] rest IH];intros Check owner fd Find;[discriminate|].
  cbn [policy forallb fst snd] in Check. apply andb_true_iff in Check as [Head Tail].
  cbn [lookup] in Find. destruct (String.eqb owner f) eqn:E.
  - injection Find as Eq. subst fd. apply String.eqb_eq in E. subst owner.
    apply orb_true_iff in Head as [Inside|Plain];[left|right;exact Plain].
    apply existsb_exists in Inside as (g & Member & Same).
    apply String.eqb_eq in Same. subst g. exact Member.
  - exact (IH Tail _ _ Find).
Qed.

Local Opaque AguaCheckerSourceProgram W U add abiFuelM exec invoke run ld64 X64Words.eqb.
Lemma literal es s values : kind es = true -> evalArgs es s = Ok values ->
  localsInit values 2 <> W 5.
Proof.
  destruct es as [|x [|y [|z es]]];try discriminate.
  destruct z;try discriminate.
  cbn [kind evalArgs evalE]. intros Different Read.
  destruct (bind_ok Read) as [a [_ ReadX]].
  destruct (bind_ok ReadX) as [rest [ReadY Full]].
  destruct (bind_ok ReadY) as [b [_ ReadZ]].
  destruct (bind_ok ReadZ) as [tail [Literal Rest]].
  cbn [bind] in Literal. destruct (bind_ok Literal) as [last [_ Reply]].
  injection Reply as T. subst tail. injection Rest as R. subst rest.
  injection Full as V. subst values. cbn [localsInit nth].
  intro Equal. rewrite Equal,X64Words.eqb_refl in Different. discriminate.
Qed.

Definition slot_arg slot (es : list expr) :=
  match es with
  | _::Var y::_ => Nat.eqb slot y
  | _ => false
  end.
Lemma second slot es s values :
  slot_arg slot es = true -> evalArgs es s = Ok values ->
  localsInit values 1 = locals s slot.
Proof.
  destruct es as [|x [|y es]];try discriminate.
  destruct y;try discriminate.
  cbn [slot_arg evalArgs evalE]. intros Equal Read.
  apply Nat.eqb_eq in Equal. subst slot.
  destruct (bind_ok Read) as [v [_ More]].
  destruct (bind_ok More) as [rest [ReadY Full]].
  cbn [bind] in ReadY. destruct (bind_ok ReadY) as [last [_ Reply]].
  injection Reply as R. subst rest. injection Full as V. subst values. reflexivity.
Qed.

(** The check for a sequence stops tracking a slot as soon as the
    remaining statements contain no dependent calls. In particular
    no frame is needed for the suffix after an env_push. *)
Definition preserves slot c :=
  AguaLPendingDeclSafe.fits c && negb (existsb (Nat.eqb slot) (AguaLBce.writes c)).
Fixpoint tracks owner slot c :=
  match c with
  | Seq a b => tracks owner slot a &&
      (quiet owner b || (preserves slot a && tracks owner slot b))
  | Ite _ a b => tracks owner slot a && tracks owner slot b
  | While _ a => quiet owner a
  | Call _ f es => guarded f es && (negb (need owner f) || slot_arg slot es)
  | _ => true
  end.

Local Notation as_run := AguaLPendingTempListScratchIwParam.as_run.
Section Loaded.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Local Notation Fits := (AguaLPendingRuleHeaders.Fits input pins).
Local Notation Sources := (AguaLPendingRuleCopies.Sources input pins).
Local Notation Live := AguaLPendingRuleBanks.Live.
Local Notation Published := (AguaLPendingRuleRecursor.Published input pins).

Definition Entry owner s :=
  (value_check owner = true -> Fits (heap s) (locals s 1)) /\
  (owner = "install_value" -> locals s 2 <> W 5) /\
  (owner = "cons_block_recs_push" ->
    Sources (heap s) (span (heap s)) (locals s 4) (locals s 5)).

Fixpoint Scope owner (k:nat) c s {struct c} : Prop :=
  match c with
  | Seq a b => Scope owner k a s /\
      forall mid, step P (exec P k) a s = Ok (Normal,mid) ->
        At owner (Datatypes.S k) a s -> Scope owner k b mid
  | Ite _ a b => Scope owner k a s /\ Scope owner k b s
  | While _ a => quiet owner a = true
  | Call _ f es => guarded f es = true /\ (need owner f = true ->
      forall values, evalArgs es s = Ok values -> Fits (heap s) (localsInit values 1))
  | _ => True
  end.

Lemma plain owner k c s : quiet owner c = true -> Scope owner k c s.
Proof.
  revert k s. induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e];intros k s Safe;cbn [quiet] in Safe;cbn [Scope];try exact I.
  - apply andb_true_iff in Safe as [A B]. split;[apply IHa;exact A|intros;apply IHb;exact B].
  - apply andb_true_iff in Safe as [A B]. exact (conj (IHa _ _ A) (IHb _ _ B)).
  - exact Safe.
  - apply andb_true_iff in Safe as [Checked Other]. split;[exact Checked|].
    intro Required. rewrite Required in Other. discriminate.
Qed.

Lemma retain owner k slot c s t :
  preserves slot c = true -> Fits (heap s) (locals s slot) ->
  step P (exec P k) c s = Ok (Normal,t) ->
  At owner (Datatypes.S k) c s -> Fits (heap t) (locals t slot).
Proof.
  intros Safe Before Run Site. unfold preserves in Safe. apply andb_true_iff in Safe as [Code Same].
  assert (Untouched : ~ In slot (AguaLBce.writes c)).
  { intro Member. assert (Hit : existsb (Nat.eqb slot) (AguaLBce.writes c) = true).
    { apply existsb_exists. exists slot. exact (conj Member (Nat.eqb_refl slot)). }
    rewrite Hit in Same. discriminate. }
  pose proof (@fsound_stepExec P k c s AguaLBce.empty Normal t Run (holds_empty s)) as Post.
  rewrite (post_locals Post slot Untouched).
  apply (AguaLPendingRuleHeaders.later input pins (heap s) (heap t) (locals s slot));[|exact Before].
  exact (AguaLPendingRuleDeclKeep.step_sound k (AguaLPendingRuleDeclKeep.all_fuel k)
    (AguaLEnvRecReadback.active (heap s)) c s Normal t Code
    (AguaLPendingRuleRecursor.initial _ (AguaLPendingRuleHistoryAllocation.reached _ _ _ _ _ _ Site))
    Run).
Qed.
Lemma tracked owner k slot c s :
  tracks owner slot c = true -> Fits (heap s) (locals s slot) -> Scope owner k c s.
Proof.
  revert k s. induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e];intros k s Safe Good;cbn [tracks] in Safe;cbn [Scope];try exact I.
  - apply andb_true_iff in Safe as [A B]. split;[exact (IHa _ _ A Good)|].
    intros mid Run Site. apply orb_true_iff in B as [Quiet|More].
    + apply plain. exact Quiet.
    + apply andb_true_iff in More as [Same Next].
      exact (IHb _ _ Next (retain _ _ _ _ _ _ Same Good Run Site)).
  - apply andb_true_iff in Safe as [A B]. exact (conj (IHa _ _ A Good) (IHb _ _ B Good)).
  - exact Safe.
  - apply andb_true_iff in Safe as [Checked Other]. split;[exact Checked|].
    intros Required values Read. rewrite Required in Other.
    rewrite (second slot args s values Other Read). exact Good.
Qed.


Lemma ci_path owner k slot a b next s kind0 :
  evalE b s = Ok kind0 -> kind0 <> W 5 ->
  tracks owner slot next = true ->
  Scope owner k (Seq (Call [slot] "erec_ci" [a;b]) next) s.
Proof.
  intros Value Different Tail. split;[apply plain;reflexivity|].
  intros mid Run Site.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Run)
    as (args & vs & u & Args & Call & Last).
  cbn [evalArgs] in Args. rewrite Value in Args.
  destruct (evalE a s) as [i|err];cbn [bind] in Args;[|discriminate].
  injection Args as Actual. subst args mid.
  apply (tracked owner k slot next (setLocs u [slot] vs) Tail). cbn [setLocs setLoc heap locals]. rewrite Nat.eqb_refl.
  exact (AguaLPendingRuleHeaders.ci_fits input pins _ _ _ _ _ _
    (AguaLPendingRuleHistoryAllocation.reached _ _ _ _ _ _ Site) Different Call).
Qed.

Lemma axiom_path k s : Scope "check_decl_axiom" k (body AguaCheckerSourceFn0211) s.
Proof.
  cbn [body AguaCheckerSourceFn0211].
  eapply ci_path;[reflexivity|exact (proj1 AguaLPendingRuleHeaders.distinct)|reflexivity].
Qed.
Lemma defn_path k s : Scope "check_decl_defn" k (body AguaCheckerSourceFn0212) s.
Proof.
  cbn [body AguaCheckerSourceFn0212].
  eapply ci_path;[reflexivity|exact (proj1 (proj2 AguaLPendingRuleHeaders.distinct))|reflexivity].
Qed.
Lemma opaque_path k s : Scope "check_decl_opaque" k (body AguaCheckerSourceFn0213) s.
Proof.
  cbn [body AguaCheckerSourceFn0213].
  eapply ci_path;[reflexivity|exact (proj1 AguaLPendingRuleHeaders.distinct)|reflexivity].
Qed.
Lemma thm_path k s : Scope "check_decl_thm" k (body AguaCheckerSourceFn0215) s.
Proof.
  cbn [body AguaCheckerSourceFn0215].
  eapply ci_path;[reflexivity|exact (proj1 (proj2 (proj2 AguaLPendingRuleHeaders.distinct)))|reflexivity].
Qed.
Lemma install_path k s : Entry "install_value" s ->
  Scope "install_value" k (body AguaCheckerSourceFn0806) s.
Proof.
  intros [_ [Kind _]]. cbn [body AguaCheckerSourceFn0806].
  eapply ci_path;[reflexivity|exact (Kind eq_refl)|reflexivity].
Qed.

Lemma built owner k slot f args next s :
  quiet owner (Call [slot] f args) = true ->
  tracks owner slot next = true ->
  (forall actual vs u, PoolSmall (heap s) ->
    invoke P (exec P k) f actual s = Ok (vs,u) -> Fits (heap u) (hd (W 0) vs)) ->
  Scope owner k (Seq (Call [slot] f args) next) s.
Proof.
  intros Quiet Tail Header. split;[apply plain;exact Quiet|].
  intros mid Run Site.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Run)
    as (actual & vs & u & _ & Call & Last).
  subst mid. apply (tracked owner k slot next (setLocs u [slot] vs) Tail).
  cbn [setLocs setLoc heap locals]. rewrite Nat.eqb_refl.
  exact (Header actual vs u (AguaLPendingRuleHistoryAllocation.reached _ _ _ _ _ _ Site) Call).
Qed.
Lemma class_path k s : Scope "class_fe_r_go" k (body AguaCheckerSourceFn0256) s.
Proof.
  cbn [body AguaCheckerSourceFn0256].
  do 8 (split;[apply plain;reflexivity|];intros ? _ _).
  apply built;[reflexivity|reflexivity|].
  intros args vs u Small Call.
  exact (AguaLPendingRuleHeaders.temporary_fits input pins _ _ _ _ _ Small Call).
Qed.
Lemma inds_path k s : Scope "cons_block_inds" k (body AguaCheckerSourceFn0346) s.
Proof.
  cbn [body AguaCheckerSourceFn0346].
  do 2 (split;[apply plain;reflexivity|];intros ? _ _).
  apply built;[reflexivity|reflexivity|].
  intros args vs u Small Call.
  exact (AguaLPendingRuleHeaders.former_fits input pins _ _ _ _ _ Small Call).
Qed.
Lemma ctors_path k s : Scope "cons_sum_ctors" k (body AguaCheckerSourceFn0349) s.
Proof.
  cbn [body AguaCheckerSourceFn0349].
  do 4 (split;[apply plain;reflexivity|];intros ? _ _).
  apply built;[reflexivity|reflexivity|].
  intros args vs u Small Call.
  exact (AguaLPendingRuleHeaders.ctor_fits input pins _ _ _ _ _ Small Call).
Qed.

(** A successful call to the outer recursor installer is not needed.
    A normal prefix through its two calls suffices to identify the
    pointer at the inner env_push. *)
Lemma recs_path k s : Entry "cons_block_recs_push" s ->
  Scope "cons_block_recs_push" k (body AguaCheckerSourceFn0347) s.
Proof.
  intros [_ [_ Input]]. specialize (Input eq_refl).
  cbn [body AguaCheckerSourceFn0347].
  split;[apply plain;reflexivity|]. intros mid Prefix Site.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Prefix)
    as (args & vs & table & Read & Copy & Last).
  cbn [evalArgs evalE bind] in Read. injection Read as Actual. subst args mid.
  destruct (AguaLPendingRuleCopies.rules input pins k (locals s 4) (locals s 5)
    (heap s) vs (heap table) (AguaLPendingRuleHistoryAllocation.reached _ _ _ _ _ _ Site)
    Input (as_run _ _ _ _ _ _ Copy)) as (d & Reply & First0 & Size & Rows).
  subst vs. split;[apply plain;reflexivity|]. intros after Body Path.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Body)
    as (actual & info & written & ReadInfo & Run & End).
  cbn [evalArgs evalE bind setLocs setLoc locals Nat.eqb hd tl] in ReadInfo.
  injection ReadInfo as Args. subst actual after.
  destruct (AguaLPendingRuleCopies.seed input pins k (locals table 1) (locals table 2)
    (locals table 3) d (locals s 5) (heap table) info (heap written) (span (heap s))
    (AguaLPendingRuleHistoryAllocation.reached _ _ _ _ _ _ Path)
    (proj1 First0) Size Rows (as_run _ _ _ _ _ _ Run))
    as (p & Ptr & _ & Room & _ & Origin).
  subst info.
  apply tracked with (slot:=8%nat);[reflexivity|].
  cbn [setLocs setLoc heap locals Nat.eqb hd]. split;[lia|exact (fun _ => Origin)].
Qed.

Lemma entry owner fd k s :
  lookup P owner = Some fd -> Entry owner s -> Scope owner k (body fd) s.
Proof.
  intros Lookup Begin0. destruct (found _ closed _ _ Lookup) as [Inside|Quiet].
  2: { apply plain. exact Quiet. }
  cbn [owners In] in Inside.
  destruct Inside as [Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]]]]]]]]];
    subst owner.
  - rewrite AguaLPendingAxiomWidth.code in Lookup. injection Lookup as Code. subst fd.
    apply axiom_path.
  - rewrite AguaLPendingImmediatePush.decl_defn_code in Lookup. injection Lookup as Code. subst fd.
    apply defn_path.
  - rewrite AguaLPendingImmediatePush.decl_opaque_code in Lookup. injection Lookup as Code. subst fd.
    apply opaque_path.
  - rewrite decl_thm_code in Lookup. injection Lookup as Code. subst fd. apply thm_path.
  - rewrite AguaLPendingImmediatePush.defn_code in Lookup. injection Lookup as Code. subst fd.
    apply tracked with (slot:=1%nat);[reflexivity|exact (proj1 Begin0 eq_refl)].
  - rewrite AguaLPendingImmediatePush.opaque_code in Lookup. injection Lookup as Code. subst fd.
    apply tracked with (slot:=1%nat);[reflexivity|exact (proj1 Begin0 eq_refl)].
  - rewrite thm_code in Lookup. injection Lookup as Code. subst fd.
    apply tracked with (slot:=1%nat);[reflexivity|exact (proj1 Begin0 eq_refl)].
  - rewrite install_code in Lookup. injection Lookup as Code. subst fd. apply install_path. exact Begin0.
  - rewrite AguaLPendingBlockTemps.class_fe_r_go_code in Lookup. injection Lookup as Code. subst fd.
    apply class_path.
  - rewrite AguaLPendingBlockPush.cons_block_inds_code in Lookup. injection Lookup as Code. subst fd.
    apply inds_path.
  - rewrite AguaLPendingBlockPush.cons_sum_ctors_code in Lookup. injection Lookup as Code. subst fd.
    apply ctors_path.
  - rewrite AguaLPendingBlockPush.cons_block_recs_push_code in Lookup. injection Lookup as Code. subst fd.
    apply recs_path. exact Begin0.
Qed.

Lemma enter owner k outputs f es s values :
  At owner (Datatypes.S k) (Call outputs f es) s ->
  Scope owner k (Call outputs f es) s ->
  evalArgs es s = Ok values ->
  Entry f (State (heap s) (localsInit values)).
Proof.
  intros Path [Guards Ready] Args. unfold guarded in Guards. apply andb_true_iff in Guards as [Base Count].
  apply andb_true_iff in Base as [Kind Length].
  split;[|split].
  - intro Check. refine (Ready _ values Args). unfold need. rewrite Check. reflexivity.
  - intro Name. subst f. exact (literal es s values Kind Args).
  - intro Name. subst f.
    change (Nat.eqb (List.length es) 6 = true) in Length.
    rewrite <- (@AguaLInlineBody.eval_args_length es s values Args) in Length.
    destruct values as [|v [|cv [|a [|b [|src [|n [|extra tail]]]]]]];try discriminate Length.
    exact (AguaLPendingRuleStored.reached input pins _ _ _ _ Path eq_refl v cv a b src n Args).
Qed.

Lemma reached owner fuel c s : At owner fuel c s ->
  match fuel with O => True | Datatypes.S k => Scope owner k c s end.
Proof.
  intro Path. unfold site in Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - destruct abiFuelM;[exact I|]. apply (entry _ _ _ _ Lookup).
    split;[|split];intro Bad;discriminate Bad.
  - exact (proj1 IH).
  - exact (proj2 IH mid Prefix (@First _ _ _ _ _ _ _ _ _ Path)).
  - destruct value;[exact (proj1 IH)|exact (proj2 IH)].
  - exact (plain _ _ _ _ IH).
  - destruct k;[exact I|exact IH].
  - pose proof (enter _ _ _ _ _ _ _ Path IH Args) as Begin0.
    destruct k;[exact I|exact (entry _ _ _ _ Lookup Begin0)].
Qed.

Lemma pair owner k outputs es s args :
  At owner (Datatypes.S k) (Call outputs "env_push" es) s ->
  evalArgs es s = Ok args -> exists v p, args = [v;p].
Proof.
  intros Site Read. pose proof (proj1 (reached _ _ _ _ Site)) as Check.
  unfold guarded in Check. apply andb_true_iff in Check as [_ Len].
  change (Nat.eqb (List.length es) 2 = true) in Len.
  rewrite <- (@AguaLInlineBody.eval_args_length es s args Read) in Len.
  destruct args as [|v [|p [|extra tail]]];try discriminate Len.
  exists v,p. reflexivity.
Qed.

Theorem direct owner k outputs es s v p :
  At owner (Datatypes.S k) (Call outputs "env_push" es) s ->
  evalArgs es s = Ok [v;p] -> owner <> "install_basis_decl" ->
  Fits (heap s) p.
Proof.
  intros Site Args Other.
  assert (Wanted : need owner "env_push" = true).
  { unfold need. rewrite (proj2 (String.eqb_neq owner "install_basis_decl") Other). reflexivity. }
  exact (proj2 (reached _ _ _ _ Site) Wanted [v;p] Args).
Qed.

Theorem preserve owner k outputs es s v p vs t :
  At owner (Datatypes.S k) (Call outputs "env_push" es) s ->
  evalArgs es s = Ok [v;p] ->
  invoke P (exec P k) "env_push" [v;p] s = Ok (vs,t) ->
  owner <> "install_basis_decl" ->
  Live (heap s) -> Published (heap s) -> Live (heap t) /\ Published (heap t).
Proof.
  intros Site Args Run Other.
  exact (AguaLPendingRuleHeaders.push input pins k v p s vs t
    (AguaLPendingRuleHistoryAllocation.reached _ _ _ _ _ _ Site)
    (direct _ _ _ _ _ _ _ Site Args Other) Run).
Qed.
End Loaded.
End AguaLPendingRulePublish.
Print Assumptions ConLeche.AguaLPendingRulePublish.AguaLPendingRulePublish.decl_thm_code
  ConLeche.AguaLPendingRulePublish.AguaLPendingRulePublish.thm_code
  ConLeche.AguaLPendingRulePublish.AguaLPendingRulePublish.install_code
  ConLeche.AguaLPendingRulePublish.AguaLPendingRulePublish.closed
  ConLeche.AguaLPendingRulePublish.AguaLPendingRulePublish.found
  ConLeche.AguaLPendingRulePublish.AguaLPendingRulePublish.literal
  ConLeche.AguaLPendingRulePublish.AguaLPendingRulePublish.second
  ConLeche.AguaLPendingRulePublish.AguaLPendingRulePublish.plain
  ConLeche.AguaLPendingRulePublish.AguaLPendingRulePublish.retain
  ConLeche.AguaLPendingRulePublish.AguaLPendingRulePublish.tracked
  ConLeche.AguaLPendingRulePublish.AguaLPendingRulePublish.ci_path
  ConLeche.AguaLPendingRulePublish.AguaLPendingRulePublish.axiom_path
  ConLeche.AguaLPendingRulePublish.AguaLPendingRulePublish.defn_path
  ConLeche.AguaLPendingRulePublish.AguaLPendingRulePublish.opaque_path
  ConLeche.AguaLPendingRulePublish.AguaLPendingRulePublish.thm_path
  ConLeche.AguaLPendingRulePublish.AguaLPendingRulePublish.install_path
  ConLeche.AguaLPendingRulePublish.AguaLPendingRulePublish.built
  ConLeche.AguaLPendingRulePublish.AguaLPendingRulePublish.class_path
  ConLeche.AguaLPendingRulePublish.AguaLPendingRulePublish.inds_path
  ConLeche.AguaLPendingRulePublish.AguaLPendingRulePublish.ctors_path
  ConLeche.AguaLPendingRulePublish.AguaLPendingRulePublish.recs_path
  ConLeche.AguaLPendingRulePublish.AguaLPendingRulePublish.entry
  ConLeche.AguaLPendingRulePublish.AguaLPendingRulePublish.enter
  ConLeche.AguaLPendingRulePublish.AguaLPendingRulePublish.reached
  ConLeche.AguaLPendingRulePublish.AguaLPendingRulePublish.pair
  ConLeche.AguaLPendingRulePublish.AguaLPendingRulePublish.direct
  ConLeche.AguaLPendingRulePublish.AguaLPendingRulePublish.preserve.
