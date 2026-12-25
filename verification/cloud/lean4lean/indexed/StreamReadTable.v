(** Recover the arrow shape as well as the graph, with no annotation
    supplied by the caller. Bottom erases all leaf indices. The empty
    graph has no domain witness, so use leaf zero in that case. *)
From Stdlib Require Import List Arith Bool NArith Lia.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower ComposeData ComposeTable
  MotiveDeclHistory StreamRead.
From Joint Require ComposeCert ComposeAdmit ComposeInfer.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition annotation env :=
  match find_decl (index 0) env with
  | Some d=>match decl_value d with
            | Some (ELam _ _ x _)=>domain x
            | _=>None
            end
  | _=>None
  end.

Definition normal a gs :=
  match gs:graph with []=>a=leaf 0 | _=>norm a=a end.
Definition hint env n :=
  match n:nat with 0=>Some (leaf 0) | _=>annotation env end.

Lemma annotation_ok a env gs : visible a env gs -> 0<length gs ->
  annotation env=Some (norm a).
Proof.
  intros vis pos. destruct (@ComposeTable.lookup a gs 0 pos) as (w & hit).
  unfold annotation. rewrite (vis 0 w pos hit). apply recover.
Qed.

Lemma inferred a env n gs : accept a env n=Some gs ->
  (hint env n=Some a <-> normal a gs).
Proof.
  intro ok. apply slice in ok as [<- [_ vis]]. destruct gs as [|w gs].
  - cbn [normal length hint]. intuition congruence.
  - change (annotation env=Some a <-> norm a=a).
    rewrite (@annotation_ok a env (w::gs) vis ltac:(cbn;lia)). intuition congruence.
Qed.

Definition scan env n :=
  match hint env n with
  | Some a=>option_map (pair a) (accept a env n)
  | None=>None
  end.

Theorem mixed env n a gs :
  scan env n=Some (a,gs) <->
  normal a gs /\ length gs=n /\ valid gs /\ visible a env gs.
Proof.
  unfold scan. rewrite <-slice. split.
  - destruct (hint env n) as [x|] eqn:ty;[|discriminate].
    destruct (accept x env n) as [ys|] eqn:ok;[|discriminate].
    intro yes. injection yes as -> ->. exact (conj (proj1 (inferred ok) ty) ok).
  - intros [shape ok]. now rewrite (proj2 (inferred ok) shape),ok.
Qed.

(** The second scanner checks the actual placement and number of rows,
    including shadowed entries. A syntax error never defaults to an
    empty word. *)
Fixpoint parse a (env:environment) : option graph :=
  match env with
  | []=>Some []
  | d::xs=>
    match parse a xs,row a (length xs) d with
    | Some gs, Some w=>if ComposeAdmit.test (length xs) w then Some (w::gs) else None
    | _,_=>None
    end
  end.

Lemma parses a env gs :
  parse a env=Some gs <-> env=table a gs /\ valid gs.
Proof.
  split.
  - induction env as [|d xs ih] in gs|-*.
    + intro yes. injection yes as <-. now split.
    + cbn [parse]. destruct (parse a xs) as [ys|] eqn:prior;[|discriminate].
      destruct (row a (length xs) d) as [w|] eqn:read;[|discriminate].
      destruct (ComposeAdmit.test (length xs) w) eqn:ok;[|discriminate].
      intro yes. injection yes as <-. destruct (ih ys eq_refl) as [-> good].
      rewrite length_table in read,ok. apply row_out in read. subst d.
      split;[reflexivity|split;[now apply ComposeInfer.inside|assumption]].
  - intros [-> valid]. induction gs as [|w xs ih];[reflexivity|].
    cbn [table parse]. rewrite (ih (proj2 valid)),length_table,row_in.
    unfold ComposeAdmit.test. now rewrite (proj2 (ComposeInfer.inside _ _) (proj1 valid)).
Qed.

Definition inspect (env:environment) :=
  match hint env (length env) with
  | Some a=>option_map (pair a) (parse a env)
  | None=>None
  end.

Lemma projects a env gs : parse a env=Some gs -> accept a env (length env)=Some gs.
Proof.
  rewrite parses,slice. intros [-> ok]. rewrite length_table.
  split;[reflexivity|]. split;[assumption|intros i w _ hit;assumption].
Qed.

Theorem whole env a gs :
  inspect env=Some (a,gs) <-> normal a gs /\ env=table a gs /\ valid gs.
Proof.
  unfold inspect. rewrite <-parses. split.
  - destruct (hint env (length env)) as [x|] eqn:ty;[|discriminate].
    destruct (parse x env) as [ys|] eqn:ok;[|discriminate].
    intro yes. injection yes as -> ->. exact (conj (proj1 (inferred (projects ok)) ty) ok).
  - intros [shape ok]. now rewrite (proj2 (inferred (projects ok)) shape),ok.
Qed.

Theorem certified env a gs :
  inspect env=Some (a,gs) <-> normal a gs /\ env=table a gs /\ certifiable env.
Proof.
  rewrite whole. split;intros [form [-> ok]];rewrite ?ComposeCert.cert in *;auto.
Qed.

Theorem admitted env a gs f :
  inspect env=Some (a,gs) /\ ComposeAdmit.limit a gs<=f <->
  normal a gs /\ check_declarations f [] (inputs a gs)=Accept env.
Proof. rewrite whole,ComposeAdmit.public. tauto. Qed.

Lemma erase_table a gs : table (norm a) gs=table a gs.
Proof.
  induction gs as [|w gs ih];[reflexivity|].
  cbn [table]. rewrite ih. unfold node,value,D. cbn [paint]. now rewrite erase.
Qed.

Lemma normalize a : norm (norm a)=norm a.
Proof. induction a;[reflexivity|cbn [norm];now rewrite IHa1,IHa2]. Qed.

Theorem complete env :
  (exists a gs, inspect env=Some (a,gs)) <->
  (exists a gs,env=table a gs) /\ certifiable env.
Proof.
  split.
  - intros (a & gs & eq). apply certified in eq as [_ [-> cert]].
    split;[now exists a,gs|assumption].
  - intros [(a & gs & ->) cert]. destruct gs as [|w xs].
    + exists (leaf 0),[]. reflexivity.
    + exists (norm a),(w::xs). rewrite certified,erase_table. split;[apply normalize|auto].
Qed.

Print Assumptions annotation_ok.
Print Assumptions inferred.
Print Assumptions mixed.
Print Assumptions parses.
Print Assumptions projects.
Print Assumptions whole.
Print Assumptions certified.
Print Assumptions admitted.
Print Assumptions erase_table.
Print Assumptions normalize.
Print Assumptions complete.
