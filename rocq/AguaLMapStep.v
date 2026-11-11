(** The constructor library's injective local renaming preserves all source
    instructions, calls, returns, loops and explicit execution errors. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLMapState.
Import ListNotations X64Words AguaL AguaLMapSource AguaLMapState.
Unset Implicit Arguments.
Module AguaLMapStep.
Definition MapContinuation f (k:stmt->state->result (signal*state)) :=
  forall c s t,Renamed f s t -> MapResult signal f (k c s) (k (mapS f c) t).
Ltac map_eval e Rel := rewrite (@map_expr_correct e _ _ _ Rel).
Ltac map_warr e Rel := rewrite (@map_warr_correct e _ _ _ Rel).
Ltac map_heap Rel := rewrite (proj1 Rel).
Ltac map_finish Rel := first [reflexivity|apply map_result_ok; first [exact Rel|apply renamed_set; assumption|apply renamed_heap; exact Rel]].
Theorem map_step_correct p k f : Injective f -> MapContinuation f k ->
  forall c s t,Renamed f s t -> MapResult signal f (step p k c s) (step p k (mapS f c) t).
Proof.
  intros Inj K; induction c as [|x e|a i e|a i e|a IHa b IHb|c a IHa b IHb|c a IHa| |es|xs name args|e|g e|
    a u i e|d di a si n|d di a si n|x a i e classes|a u i e];
    intros s t Rel; cbn [mapS step].
  - map_finish Rel.
  - map_eval e Rel; destruct (evalE e s); cbn [bind]; map_finish Rel.
  - map_eval i Rel; map_eval e Rel; map_heap Rel.
    destruct (evalE i s),(evalE e s); cbn [bind]; try reflexivity.
    destruct (bound w (bytes (heap s) a)); map_finish Rel.
  - map_eval i Rel; map_eval e Rel; map_heap Rel.
    destruct (evalE i s),(evalE e s); cbn [bind]; try reflexivity.
    destruct (bound w (words (heap s) (tier0 a))); map_finish Rel.
  - eapply map_result_bind; [exact (IHa s t Rel)|].
    intros r u v Frame; destruct r; [exact (IHb u v Frame)|map_finish Frame|map_finish Frame].
  - rewrite (map_cond_correct c f s t Rel).
    destruct (evalC c s) as [v|err]; cbn [bind]; [destruct v|reflexivity].
    + exact (IHa s t Rel).
    + exact (IHb s t Rel).
  - rewrite (map_cond_correct c f s t Rel).
    destruct (evalC c s) as [v|err]; cbn [bind]; [destruct v|reflexivity].
    + eapply map_result_bind; [exact (IHa s t Rel)|].
      intros r u v Frame; destruct r; try (map_finish Frame).
      apply (K (While c a) u v Frame).
    + map_finish Rel.
  - map_finish Rel.
  - rewrite (map_args_correct es f s t Rel); destruct (evalArgs es s); cbn [bind]; map_finish Rel.
  - rewrite (map_args_correct args f s t Rel); destruct (evalArgs args s) as [vs|err]; cbn [bind]; [|reflexivity].
    eapply map_result_bind; [apply map_invoke; exact Rel|].
    intros rs u v Frame; apply map_result_ok,renamed_sets; assumption.
  - map_eval e Rel; destruct (evalE e s); reflexivity.
  - map_eval e Rel; map_heap Rel; destruct (evalE e s); cbn [bind]; map_finish Rel.
  - map_eval u Rel; map_eval i Rel; map_eval e Rel; map_heap Rel.
    destruct (evalE u s),(evalE i s),(evalE e s); cbn [bind]; try reflexivity.
    destruct (bound w0 (words (heap s) (tierA a w))); map_finish Rel.
  - map_warr d Rel; map_eval di Rel; map_warr a Rel; map_eval si Rel; map_eval n Rel; map_heap Rel.
    destruct (evalWarr d s),(evalE di s),(evalWarr a s),(evalE si s),(evalE n s); cbn [bind]; try reflexivity.
    destruct (blockBound w w1 (words (heap s) t0) && blockBound w0 w1 (words (heap s) t1)); map_finish Rel.
  - map_warr d Rel; map_eval di Rel; map_eval si Rel; map_eval n Rel; map_heap Rel.
    destruct (evalWarr d s),(evalE di s),(evalE si s),(evalE n s); cbn [bind]; try reflexivity.
    destruct (blockBound w w1 (words (heap s) t0) && blockBound w0 w1 (src8 (heap s) a)); map_finish Rel.
  - map_eval i Rel; map_eval e Rel; map_heap Rel.
    destruct (evalE i s),(evalE e s); cbn [bind]; try reflexivity.
    destruct ((U w<=?U w0)%Z && (U w0<=?Z.of_nat (List.length (src8 (heap s) a)))%Z); map_finish Rel.
  - map_eval u Rel; map_eval i Rel; map_eval e Rel; map_heap Rel.
    destruct (evalE u s),(evalE i s),(evalE e s); cbn [bind]; try reflexivity.
    destruct (U w0 / 2 <? Z.of_nat (List.length (words (heap s) (tierA a w))))%Z; map_finish Rel.
Qed.
Print Assumptions map_step_correct.
End AguaLMapStep.
