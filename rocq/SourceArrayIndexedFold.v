(** A bounded source for-loop over an array's indices reads each element
    once, in order, including the optional-read branch in the source. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourcePredictionCoverage.
Import ListNotations.
Unset Implicit Arguments.
Module SourceArrayIndexedFold.
Lemma mapped_fold A B S(f:A->B)(step:S->B->S)xs:forall s,
 fold_left step(map f xs)s=fold_left(fun s x=>step s(f x))xs s.
Proof. induction xs;intro s;[reflexivity|cbn[map fold_left];apply IHxs]. Qed.
Lemma options A(xs:list A):map(nth_error xs)(seq 0(length xs))=map Some xs.
Proof.
 induction xs as[|x rest IH];[reflexivity|cbn[length seq map nth_error]].
 rewrite SourcePredictionCoverage.sequence_succ,map_map.
 change(Some x::map(nth_error rest)(seq 0(length rest))=Some x::map Some rest).
 rewrite IH;reflexivity.
Qed.
Definition run A S(step:S->A->S)(xs:list A)(s:S):=
 fold_left(fun acc i=>match nth_error xs i with Some x=>step acc x|None=>acc end)(seq 0(length xs))s.
Theorem exact A S(step:S->A->S)xs s:run A S step xs s=fold_left step xs s.
Proof.
 unfold run;change(fold_left(fun acc i=>(fun acc ox=>match ox with Some x=>step acc x|None=>acc end)acc(nth_error xs i))(seq 0(length xs))s=fold_left step xs s).
 rewrite<-mapped_fold,options,mapped_fold;reflexivity.
Qed.
End SourceArrayIndexedFold.
Print Assumptions SourceArrayIndexedFold.exact.
