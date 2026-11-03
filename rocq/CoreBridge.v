(** Construct the existing checker interface from the primitive upstream
    laws and explicit classical meta-logic. Every derived class field is
    supplied by a theorem in Primitive.v, not by an extra assumption.

    Naming correspondence: the legacy interface's [univ] is the RAW tower
    [tg]; its [typeU], which interprets Sort, is upstream's [tyU = univ]. *)
From ConLeche Require Import Primitive SetTheory.

Set Implicit Arguments.
Module P := ConLeche.Primitive.Primitive.

Definition fromCore {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C) : SetTheory V.
Proof.
  refine {| classic_em := P.classic M;
    Mem := P.mem C;
    ext := P.ext H;
    upair := P.pair C;
    mem_upair := P.pair_spec H;
    sUnion := P.union C;
    mem_sUnion := P.union_spec H;
    power := P.power C;
    mem_power := P.power_spec H;
    regularity := P.regularity H;
    image := P.image C;
    mem_image := P.image_spec H;
    univChain := P.chain C;
    univChain_mem := P.chain_mem H;
    univChain_tg := P.chain_tg H;
    sep := P.sep C M;
    mem_sep := P.mem_sep M H;
    pt := P.pt C M;
    sfst := P.sfst C M;
    ssnd := P.ssnd C M;
    kpair := P.kpair C;
    sfst_kpair := P.sfst_kpair M H;
    ssnd_kpair := P.ssnd_kpair M H;
    univ := P.tg C M;
    mem_univ_zero := P.mem_prop M H;
    univ_mem_succ := P.tg_mem_succ M H;
    univ_mono := _;
    graph := P.graph C;
    piSet := P.piSet C M;
    app := P.app C M;
    app_pt := P.app_pt C M;
    app_graph := _;
    graph_ne_pt := _;
    graph_congr := _;
    piSet_congr := _;
    graph_mem_piSet := _;
    app_mem_piSet := _;
    graph_app_eq := _;
    piSet_dom_unique := _;
    piSet_mem_univ := _;
    sep_mem_univ := _;
    pt_not_mem_univ_zero := P.pt_not_mem_prop M H;
    pt_subsingleton := _;
    graph_not_mem_pt := _ |}.
  - intros m n x hle hx. exact (P.tg_mono M H x hle hx).
  - intros f a x hx. exact (P.app_graph M H f a x hx).
  - intros f a. exact (P.graph_ne_pt M H f a).
  - intros f g a heq. exact (P.graph_congr H a f g heq).
  - intros a b d heq. exact (P.piSet_congr M H a b d heq).
  - intros a f b hf. exact (P.graph_mem_piSet M H a b f hf).
  - intros a f x b hf hx. exact (P.app_mem_piSet M H a b f x hf hx).
  - intros a f b hf. exact (P.graph_app_eq M H a b f hf).
  - intros a d f b e hf hg. exact (P.piSet_dom_unique M H a b d e f hf hg).
  - intros n a b hn ha hb. exact (@P.piSet_mem_tg V C M H n a b hn ha hb).
  - intros n a pred ha. exact (P.sep_mem_tg M H n a pred ha).
  - intros x y hx hy. exact (P.pt_subsingleton M H x y hx hy).
  - intros f a. exact (P.graph_not_mem_pt M H f a).
Defined.
Arguments fromCore {V} C M H.

Section Correspondence.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).

Theorem typeU_fromCore_zero : @typeU V (fromCore C M H) 0 = P.prop C M.
Proof. reflexivity. Qed.

Theorem typeU_fromCore_pos : forall n, n <> 0 ->
  @typeU V (fromCore C M H) n =
    P.sep C M (P.tg C M n)
      (fun x => P.mem C x (P.prop C M) \/ (x <> P.pt C M /\ ~ P.mem C (P.pt C M) x)).
Proof. intros [|n] hn; [contradiction|reflexivity]. Qed.

Theorem point_fromCore_inhabited : exists x, @Mem V (fromCore C M H) x (@pt V (fromCore C M H)).
Proof. exists (P.ptTag C M); apply P.pt_inhabited; exact H. Qed.

End Correspondence.

Print Assumptions fromCore.
Print Assumptions typeU_fromCore_pos.
