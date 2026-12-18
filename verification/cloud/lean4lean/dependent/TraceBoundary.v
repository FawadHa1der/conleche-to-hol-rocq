(** How expressive is declaration-trace well-formedness in the pinned port?
    The answer turns on the exact type of vid_wf_iotas.  It asks that both
    sides are typed and closed, with no syntactic link to a recursor. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax Universes SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory InjectivityPreservation.
Import ListNotations.
Unset Implicit Arguments.

Definition equation_block (df : VDefEq) : VInductDecl :=
  {| vid_uvars := vdf_uvars df; vid_nparams := 0;
     vid_types := []; vid_recs := []; vid_iotas := [df] |}.

Theorem arbitrary_equation_step E df :
  VDefEqWF E df ->
  VDeclWF E (VDInduct (equation_block df)) (venv_add_defeq E df).
Proof.
  intro typed. apply VDeclWF_induct; [|reflexivity].
  constructor; cbn.
  - intros cv h. contradiction.
  - constructor.
  - intros cv h. contradiction.
  - intros cv h. contradiction.
  - intros E1 _ cv h. contradiction.
  - intros E1 E2 _ _ cv h. contradiction.
  - intros E1 E2 E3 e1 e2 e3 x [ex | []].
    inversion e1; inversion e2; inversion e3; subst. exact typed.
Qed.

Theorem trace_exact E : VEnvTraceWF E <-> VEnvWF E.
Proof.
  split; [exact (@VEnvTraceWF_to_VEnvWF E)|].
  intro wf. induction wf as [|E n c F wf ih ty add|E d wf ih ty].
  - exists []. constructor.
  - destruct ih as [ds trace].
    exists (VDAxiom {| vcv_const := c; vcv_name := n |} :: ds).
    eapply VEnvDeclsWF_decl; [eapply VDeclWF_axiom|exact trace]; eassumption.
  - destruct ih as [ds trace]. exists (VDInduct (equation_block d) :: ds).
    exact (@VEnvDeclsWF_decl E _ _ ds (arbitrary_equation_step E d ty) trace).
Qed.

Corollary trace_does_not_imply_injectivity :
  ~ (forall E, VEnvTraceWF E -> DefEqInjectivity E).
Proof.
  intros h. apply not_all_VEnvWF_DefEqInjectivity.
  intros E wf. exact (h E (proj2 (trace_exact E) wf)).
Qed.

(** Even requiring a type and a constructor in the block leaves the same
    problem. Reuse the port's concrete Eq block, changing only vid_iotas. *)
Definition with_equation (d : VInductDecl) (df : VDefEq) : VInductDecl :=
  {| vid_uvars := vid_uvars d; vid_nparams := vid_nparams d;
     vid_types := vid_types d; vid_recs := vid_recs d;
     vid_iotas := df :: vid_iotas d |}.

Lemma with_equation_wf E d df :
  VInductDeclWF E d -> VDefEqWF E df ->
  VInductDeclWF E (with_equation d df).
Proof.
  intros hd he. destruct hd as [hf hn hu ht hc hr hi].
  constructor; try assumption.
  intros E1 E2 E3 h1 h2 h3 x [-> | hx].
  - eapply VDefEqWF_mono; [|exact he].
    exact (venv_ordered_trans (venv_add_const_vals_ordered h1)
      (venv_ordered_trans (venv_add_const_vals_ordered h2)
                          (venv_add_const_vals_ordered h3))).
  - exact (hi E1 E2 E3 h1 h2 h3 x hx).
Qed.

Theorem eq_trace_breaks_separation :
  exists E,
    VEnvDeclsWF [VDInduct (with_equation eqInductDecl bad_sort_forall_df)] E /\
    VIsDefEqU E 0 [] (VSort VLZero) (VForallE (VSort VLZero) (VSort VLZero)) /\
    ~ DefEqInjectivity E.
Proof.
  pose proof (with_equation_wf _ _ _ eqInductDecl_WF_empty bad_sort_forall_df_WF) as hw.
  destruct (exists_addInduct hw) as [E add].
  exists E. split.
  - eapply VEnvDeclsWF_decl; [exact (@VDeclWF_induct _ _ _ hw add)|constructor].
  - assert (bad : VIsDefEqU E 0 [] (VSort VLZero) (VForallE (VSort VLZero) (VSort VLZero))).
    { exists (VSort (VLSucc VLZero)).
      exact (@VDF_extra E 0 [] bad_sort_forall_df []
          (addInduct_iotas add (or_introl eq_refl)) (Forall_nil _) eq_refl). }
    split; [exact bad|].
    intro inj. exact (@defeq_sort_forallE_inv E inj 0 [] _ _ _ I bad).
Qed.

Print Assumptions arbitrary_equation_step.
Print Assumptions trace_exact.
Print Assumptions trace_does_not_imply_injectivity.
Print Assumptions eq_trace_breaks_separation.
