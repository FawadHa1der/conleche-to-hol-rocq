(** Checked inductive and ordinary declarations can alternate. The
    certificate is for successful runs of the actual admission functions
    in this fragment, without a supplied partition of the output list. *)
From Stdlib Require Import List NArith Arith.
From LeanPort Require Import Syntax Checker Primitives SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import Generated Singleton SingletonBridge LimitDecl LimitGate
  PrefixMatchReplay PrefixMatchRead PrefixMatch PrefixMatchBridge PrefixMatchInst
  PrefixMatchAlias.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Inductive event :=
| block_in (f:form) (fuel:nat) (proposals:environment)
| alias_in (s:style) (fuel:nat) (n:name) (ps:list name) (origin:name) (us:list level).

Definition supported ev :=
  match ev with
  | block_in _ _ _ => True
  | alias_in _ _ n _ _ _ => primitive_lookup n = None
  end.

Definition execute env ev :=
  match ev with
  | block_in f k recs => run f k env recs
  | alias_in s k n ps origin us => specialize_to k env s n ps origin us
  end.

Fixpoint stream env events :=
  match events with
  | [] => Accept env
  | ev::rest => Syntax.bind (execute env ev) (fun ds => stream ds rest)
  end.

Inductive chunks : environment -> Prop :=
| nil_ok : chunks []
| block_ok f ds : chunks ds -> chunks (issued f ++ ds)
| constant_ok ds s n ps ty e : chunks ds -> chunks (entry s n ps ty e :: ds).

Lemma roles ds : chunks ds -> Forall ordinary ds.
Proof.
  induction 1 as [|f ds _ ih|ds s n ps ty e _ ih].
  - constructor.
  - apply Forall_app. split; [destruct f as [[]|]; repeat constructor|exact ih].
  - constructor; [destruct s; exact I|exact ih].
Qed.

Lemma execute_preserves ev env tr A ds :
  supported ev -> certified env tr A -> execute env ev = Accept ds ->
  exists d E, certified ds (d::tr) E /\ (chunks env -> chunks ds).
Proof.
  intros ok old go. destruct ev as [f k recs|s k n ps origin us].
  - destruct (admitted old go) as [E [next _]].
    destruct (extend (history old) (safe old) (all_names (proj1 (proj2 (recover old)))) go)
      as [F [eq _]].
    exists (VDInduct (projected f)),E. split; [exact next|].
    rewrite eq. apply block_ok.
  - destruct (reference old ok go) as (v & E & next & _).
    exists (result_decl s v),E. split; [exact next|].
    apply accepted_bind in go as [ty [_ h]].
    rewrite (proj2 (returned ok h)). apply constant_ok.
Qed.

Theorem prefix env tr A events ds :
  Forall supported events -> certified env tr A -> stream env events = Accept ds ->
  exists more E, length more = length events /\ certified ds (more ++ tr) E /\
    (chunks env -> chunks ds).
Proof.
  intros allowed. revert env tr A. induction allowed as [|ev events a _ ih]; intros env tr A old h.
  - injection h as <-. exists [],A. auto.
  - apply accepted_bind in h as [mid [ok rest]].
    destruct (execute_preserves a old ok) as [d [B [step one]]].
    destruct (ih _ _ _ step rest) as (tail & E & len & final & many).
    exists (tail ++ [d]), E. split.
    + rewrite length_app, len. cbn. apply Nat.add_1_r.
    + rewrite <- app_assoc. exact (conj final (fun x => many (one x))).
Qed.

Theorem accepted events ds :
  Forall supported events -> stream [] events = Accept ds ->
  exists tr E, length tr = length events /\ certified ds tr E /\ chunks ds /\
    rebuild ds = Some E /\ corresponds ds E /\ sound E.
Proof.
  intros ok h. destruct (prefix ok start h) as (tr & E & len & cert & well).
  rewrite app_nil_r in cert. exists tr,E.
  exact (conj len (conj cert (conj (well nil_ok) (recover cert)))).
Qed.

Theorem program_constants events ds ps g G n us fuel :
  Forall supported events -> stream [] events = Accept ds ->
  forall E, rebuild ds = Some E -> VCtxWF E (length ps) G ->
    ((exists ty, infer fuel ds ps g (EConst n us) = Accept ty) <->
     0 < fuel /\ exists x, CallReader.read ps 0 (EConst n us) = Some x /\
       VExprWF E (length ps) G x).
Proof.
  intros ok h E rebuilt wg.
  destruct (accepted ok h) as (tr & A & _ & certified & formed & a & rel & _).
  rewrite rebuilt in a. injection a as <-.
  exact (constant_exact g n us fuel rel (roles formed)
    (VEnvDeclsWF_to_VEnvWF (history certified)) wg).
Qed.

Print Assumptions roles.
Print Assumptions execute_preserves.
Print Assumptions prefix.
Print Assumptions accepted.
Print Assumptions program_constants.
