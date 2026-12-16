(** Elementary continuations shared by the inference, parameter and
    level-substitution procedures. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingWorkerGraphEffects
  AguaLPendingChildRead AguaLPendingChildScope AguaLPendingKeyValues AguaLPendingKeyScope
  AguaLPendingMissScope AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaPromotionList AguaLPendingWorkerGraphEffects AguaLPendingKeyScope.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingKeySites.
Local Notation P := AguaCheckerSourceProgram.
Module C := AguaLPendingChildRead.
Module D := AguaLPendingChildScope.
Module K := AguaLPendingKeyScope.
Module V := AguaLPendingKeyValues.
Local Opaque AguaCheckerSourceProgram W U run exec invoke ld64.

Lemma call o k xs f args s (Q B:state -> Prop) :
  f <> "intern_sort" ->
  (forall values vs t, evalArgs args s = Ok values ->
    run P k f values (heap s) = Ok (vs,t) ->
    C.Post (heap s) t -> Result f vs t -> NameAt o f (heap s) values ->
    Q (setLocs (State t (locals s)) xs vs)) ->
  Scope o k (Call xs f args) s Q B.
Proof.
  intros Other Next. split;[intro E;contradiction|].
  intros values vs u Args Call Post Out Name.
  rewrite invoke_from_run in Call.
  destruct (run P k f values (heap s)) as [[reply t]|err] eqn:Run;[|discriminate].
  injection Call as Reply End. subst vs u. exact (Next _ _ _ Args Run Post Out Name).
Qed.

Lemma output o k xs f args s (Q B:state -> Prop) :
  f <> "intern_sort" -> returns f = true ->
  (forall vs t, C.Post (heap s) t -> Readable t (hd (W 0) vs) ->
    Q (setLocs (State t (locals s)) xs vs)) ->
  Scope o k (Call xs f args) s Q B.
Proof.
  intros Other Produces Next. apply call;[exact Other|].
  intros args' vs t _ _ After Value _. exact (Next _ _ After (Value Produces)).
Qed.

Lemma assign o k j e s (Q B:state -> Prop) :
  (forall v, evalE e s = Ok v -> D.Supply o (Assign j e) s -> Q (setLoc s j v)) ->
  Scope o k (Assign j e) s Q B.
Proof.
  intros Next r t Run _ Supply. cbn [step] in Run.
  destruct (bind_ok Run) as [v [Read End]]. injection End as Eq Last. subst r t.
  exact (Next _ Read Supply).
Qed.
Lemma guard o k test reason s (Q B:state -> Prop) :
  (evalC test s = Ok false -> Q s) ->
  Scope o k (Ite test (Stop (Const reason)) Skip) s Q B.
Proof.
  intros Next [|] Test.
  - intros r t Run. cbn [step evalE bind] in Run. discriminate.
  - intros r t Run _ _. cbn [step] in Run. injection Run as Eq Last.
    subst r t. exact (Next Test).
Qed.
Lemma skip o k s (Q B:state -> Prop) : Q s -> Scope o k Skip s Q B.
Proof. intros Next r t Run _ _. injection Run as Eq Last. subst r t. exact Next. Qed.
Lemma branch o k test a s (Q B:state -> Prop) :
  (evalC test s = Ok true -> Scope o k a s Q B) ->
  (evalC test s = Ok false -> Q s) ->
  Scope o k (Ite test a Skip) s Q B.
Proof. intros Yes No [|] H;[exact (Yes H)|exact (skip _ _ _ _ _ (No H))]. Qed.
Lemma ignore_return o k es s (Q B:state -> Prop) :
  returns o = false -> Scope o k (Return es) s Q B.
Proof. intros Other vs _ _ H. congruence. Qed.
Lemma leave o k test es s (Q B:state -> Prop) :
  returns o = false -> Q s -> Scope o k (Ite test (Return es) Skip) s Q B.
Proof.
  intros Other Next. apply branch;[intros _;apply ignore_return;exact Other|intros _;exact Next].
Qed.
Lemma result_var o k x s (Q B:state -> Prop) :
  Readable (heap s) (locals s x) -> Scope o k (Return [Var x]) s Q B.
Proof.
  intros Read vs Eval _ _. change (Ok [locals s x] = Ok vs) in Eval.
  injection Eval as Same. subst vs. exact Read.
Qed.
Lemma sort o k x xs s (Q B:state -> Prop) :
  Readable (heap s) (locals s x) -> (forall u, Q u) ->
  Scope o k (Call xs "intern_sort" [Var x]) s Q B.
Proof.
  intros Read Next. split;[|intros;apply Next].
  intros _ h Eval. change (Ok [locals s x] = Ok [h]) in Eval.
  injection Eval as Same. subst h. exact Read.
Qed.
Lemma param o k xs x s (Q B:state -> Prop) :
  (o = "str_param_sort" \/ o = "lv_intern") ->
  C.Good (heap s) ->
  (forall vs t, C.Post (heap s) t -> Readable t (hd (W 0) vs) ->
    Q (setLocs (State t (locals s)) xs vs)) ->
  Scope o k (Call xs "intern_param" [Var x]) s Q B.
Proof.
  intros Origin Before Next. apply call;[discriminate|].
  intros values vs t Eval Run After _ Name.
  change (Ok [locals s x] = Ok values) in Eval. injection Eval as Eq. subst values.
  exact (Next vs t After (V.param k (State (heap s) (localsInit [])) (locals s x) vs
      (State t (localsInit [])) Before After (Name eq_refl Origin (locals s x) eq_refl)
    (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run))).
Qed.
Lemma succ o k xs x s (Q B:state -> Prop) :
  C.Good (heap s) -> Readable (heap s) (locals s x) ->
  (forall vs t, C.Post (heap s) t -> Readable t (hd (W 0) vs) ->
    Q (setLocs (State t (locals s)) xs vs)) ->
  Scope o k (Call xs "intern_succ" [Var x]) s Q B.
Proof.
  intros Before Read Next. apply call;[discriminate|].
  intros values vs t Eval Run After _ _.
  change (Ok [locals s x] = Ok values) in Eval. injection Eval as Eq. subst values.
  exact (Next vs t After (V.succ k (State (heap s) (localsInit [])) (locals s x) vs
      (State t (localsInit [])) Before After Read
    (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run))).
Qed.
Lemma pair o k xs f x y s (Q B:state -> Prop) :
  (f = "intern_max" \/ f = "intern_imax") ->
  C.Good (heap s) -> Readable (heap s) (locals s x) -> Readable (heap s) (locals s y) ->
  (forall vs t, C.Post (heap s) t -> Readable t (hd (W 0) vs) ->
    Q (setLocs (State t (locals s)) xs vs)) ->
  Scope o k (Call xs f [Var x;Var y]) s Q B.
Proof.
  intros Kind Before A D Next. apply call;[destruct Kind as [Eq|Eq];congruence|].
  intros values vs t Eval Run After _ _.
  change (Ok [locals s x;locals s y] = Ok values) in Eval. injection Eval as Eq. subst values.
  apply (Next vs t After). destruct Kind as [Eq|Eq];subst f.
  - exact (V.max k (State (heap s) (localsInit [])) (locals s x) (locals s y) vs
      (State t (localsInit [])) Before After A D (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run)).
  - exact (V.imax k (State (heap s) (localsInit [])) (locals s x) (locals s y) vs
      (State t (localsInit [])) Before After A D (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run)).
Qed.

Ltac sequence :=
  lazymatch goal with
  | |- K.Scope ?o ?k (Seq ?a ?b) ?s ?q ?br =>
    change (K.Scope o k a s (fun u => K.Scope o k b u q br) br)
  end.
Ltac do_call := sequence;apply call;[discriminate|cbv beta].
Ltac do_output := sequence;apply output;[discriminate|reflexivity|cbv beta].
Ltac do_guard := sequence;apply guard;cbv beta.
Ltac do_assign := sequence;apply assign;cbv beta.
Ltac do_branch := sequence;apply branch;cbv beta.
Ltac do_leave := sequence;apply leave;[reflexivity|cbv beta].
Ltac do_finish Evidence := do_guard;intros _;apply result_var;exact Evidence.
Ltac do_sort Evidence :=
  sequence;apply sort;[exact Evidence|cbv beta;intro;apply free;[reflexivity|reflexivity|intros;reflexivity|intros;reflexivity]].
End AguaLPendingKeySites.
