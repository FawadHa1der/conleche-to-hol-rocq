(** Type transport by repeatedly unfolding bare constants on either
    side of a comparison. No assumption that the intermediate types
    are syntactically equal is required. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax Checker Primitives Declarations SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import Generated PureMoreTrace CallReader CrossBase PrefixMatch
  PrefixMatchBridge PrefixMatchAlias PrefixMatchStream PrefixMatchDelta
  ReadSub ReadSubAlpha BodyCalc BodyTyping BodyAdmission BodyOrder.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition convert ds ps a b :=
  expr_eqb (walk (length ds) ds ps a) (walk (length ds) ds ps b).

Section History.
Context {ds:environment} {tr:list VDecl} {A:VEnv} {ps:list name}
  (formed:chunks ds) (state:certified ds tr A).
Let U := length ps.
Let wf := VEnvDeclsWF_to_VEnvWF (history state).

Theorem steps k G : VCtxWF A U G -> forall e,
  e = walk k ds ps e \/
  exists X Y, read ps 0 e = Some X /\ read ps 0 (walk k ds ps e) = Some Y /\
    VIsDefEqU A U G X Y.
Proof.
  intro ctx. induction k as [|k ih]; intro e; cbn [walk]; [now left|].
  destruct (advance ds ps e) as [x|] eqn:next; [|now left]. right.
  destruct e; try discriminate. cbn [advance] in next.
  destruct (core_unfold ds ps (EConst n l)) as [y| |] eqn:h; try discriminate.
  rewrite next in h.
  destruct (delta formed state h) as (ty & X & Y & T & _ & rx & ry & _ & eq).
  destruct (ih x) as [done|[Y' [Z [ry' [z more]]]]].
  - rewrite <- done. exists X,Y. split; [exact rx|]. split; [exact ry|].
    exists T. apply eq.
  - rewrite ry in ry'. injection ry' as <-. exists X,Z.
    split; [exact rx|]. split; [exact z|].
    exact (VIsDefEqU_trans wf (safe state) ctx (ex_intro _ T (eq G)) more).
Qed.

Theorem typed_path k G e X T :
  VCtxWF A U G -> read ps 0 e = Some X -> VHasType A U G X T ->
  exists Y, read ps 0 (walk k ds ps e) = Some Y /\ VIsDefEq A U G X Y T.
Proof.
  intros ctx r t. destruct (steps k ctx e) as [same|[P [Y [a [b eq]]]]].
  - rewrite <- same. now exists X.
  - rewrite r in a. injection a as <-. exists Y.
    exact (conj b (VIsDefEqU_of_l wf (safe state) ctx eq t)).
Qed.

Theorem transport G e t X T :
  VCtxWF A U G -> read ps 0 e = Some T -> convert ds ps e t = true ->
  VHasType A U G X T ->
  exists S, read ps 0 t = Some S /\ VHasType A U G X S.
Proof.
  intros ctx r c ty.
  destruct (VIsDefEq_isType wf ctx ty) as [u ht].
  destruct (typed_path (length ds) ctx r ht) as [Y [b eq]].
  pose proof (read_eqb b c) as y.
  pose proof (VDF_defeqDF eq ty) as tmp.
  destruct (steps (length ds) ctx t) as [same|[P [Z [a [d more]]]]].
  - exists Y. split; [now rewrite same|exact tmp].
  - rewrite y in d. injection d as <-.
    exists P. exact (conj a (VHasType_defeqU_r wf (safe state) ctx
      (VIsDefEqU_symm more) tmp)).
Qed.

(** Header and inferred type may be distinct, even as read. *)
Theorem converted_entry fuel s n ty e next inferred :
  primitive_lookup n = None ->
  grade expr_eqb ds ps [] e = Some inferred -> convert ds ps inferred ty = true ->
  admit fuel ds (submit s n ps ty e) = Accept next -> Extension ds tr next.
Proof.
  intros np shape conv ok. destruct (returned np ok) as [free ->].
  pose proof (proj1 (proj2 (recover state))) as rel.
  destruct (@typed ds A ps expr_eqb rel (@read_eqb ps) e [] [] _ eq_refl shape)
    as [x [T [ex [t proof]]]].
  destruct (@transport [] _ _ x T I t conv proof) as [S [r p]].
  set (v := semantic n (length ps) S x).
  destruct (@entry_valid s A v wf p (proj1 (all_names rel n) free)) as [E [step sched]].
  exists (result_decl s v),E. split; [|apply constant_ok].
  constructor.
  - exact (entry_scan s n ex r (parsed state)).
  - exact (VEnvDeclsWF_decl step (history state)).
  - exact (scheduled_declaration wf (safe state) step sched).
Qed.

(** A comparison that requires delta can also be at the root of a
    dependent application. Keep the original argument when instantiating
    the codomain. Only its type is compared by unfolding. *)
Theorem converted_application fuel f x n bi D B ty result_type :
  grade expr_eqb ds ps [] f = Some (EPi n bi D B) ->
  grade expr_eqb ds ps [] x = Some ty -> convert ds ps ty D = true ->
  infer fuel ds ps empty_context (EApp f x) = Accept result_type ->
  result_type = instantiate B x /\
  exists F X T, read ps 0 f = Some F /\ read ps 0 x = Some X /\
    read ps 0 result_type = Some T /\ VHasType A U [] (VApp F X) T.
Proof.
  intros fn arg c success. destruct fuel as [|k]; [discriminate|].
  rewrite infer_step_eq in success. cbn [infer_step] in success.
  apply accepted_bind in success as [r [inf ok]].
  assert (a : infer (S k) ds ps empty_context f = Accept r) by exact inf.
  rewrite (@agrees expr_eqb _ ds ps f empty_context _ _ fn a) in ok.
  destruct k as [|k]; [discriminate|].
  rewrite whnf_pi in ok. cbn [Syntax.bind] in ok.
  apply accepted_bind in ok as [_ [_ ok]]. injection ok as <-.
  split; [reflexivity|].
  pose proof (proj1 (proj2 (recover state))) as rel.
  destruct (@typed ds A ps expr_eqb rel (@read_eqb ps) f [] [] _ eq_refl fn)
    as [F [FT [rf [rt op]]]].
  destruct (@typed ds A ps expr_eqb rel (@read_eqb ps) x [] [] _ eq_refl arg)
    as [X [XT [rx [rxt val]]]].
  destruct (@transport [] _ _ X XT I rxt c val) as [S [q p]].
  cbn [read length] in rt. rewrite q in rt.
  destruct (read ps 1 B) as [C|] eqn:b; [|discriminate]. injection rt as <-.
  exists F,X,(vinst0 C X).
  exact (conj rf (conj rx (conj (read_instantiate b rx) (VHasType_app op p)))).
Qed.

End History.

Print Assumptions steps.
Print Assumptions typed_path.
Print Assumptions transport.
Print Assumptions converted_entry.
Print Assumptions converted_application.
