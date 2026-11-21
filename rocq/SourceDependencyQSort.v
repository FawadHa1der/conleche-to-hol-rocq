(** Value transcription of the pinned Array.qpartition/qsort, including
    median selection and the source's inclusive left recursion [lo,mid].
    Explicit fuel represents the recursive evaluator; permutation is
    proved independently of fuel. Adequate fuel and sortedness follow
    from the partition invariants and are separate obligations. *)
From Stdlib Require Import Lists.List Sorting.Permutation Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourceDependencySortSwap.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDependencyQSort.
Module S:=SourceDependencySortSwap.
Definition swapIf(xs:list nat)i j:=if nth i xs 0<?nth j xs 0 then S.swap nat xs j i else xs.
Definition median xs lo hi:=let mid:=(lo+hi)/2 in
 let xs:=swapIf xs mid lo in let xs:=swapIf xs hi lo in swapIf xs mid hi.
Fixpoint scan fuel xs pivot i k hi:=match fuel with
 |0=>(i,S.swap nat xs i hi)
 |S fuel=>if nth k xs 0<?pivot then scan fuel(S.swap nat xs i k)pivot(S i)(S k)hi
  else scan fuel xs pivot i(S k)hi end.
Definition partition xs lo hi:=let ys:=median xs lo hi in scan(hi-lo)ys(nth hi ys 0)lo lo hi.
Fixpoint sort fuel xs lo hi:=match fuel with
 |0=>xs|S fuel=>if lo<?hi then let(mid,ys):=partition xs lo hi in
  if hi<=?mid then ys else sort fuel(sort fuel ys lo mid)(S mid)hi else xs end.
Definition run(xs:list nat)lo hi:=match xs with
 |[]=>[]|_=>let lo:=Nat.min lo(length xs-1)in let hi:=Nat.max lo(Nat.min hi(length xs-1))in
 sort(length xs)xs lo hi end.
Definition all xs:=run xs 0(length xs-1).
Theorem swapIf_perm xs i j:Permutation(swapIf xs i j)xs.
Proof. unfold swapIf;destruct(nth i xs 0<?nth j xs 0);[apply S.permutation|reflexivity]. Qed.
Theorem median_perm xs lo hi:Permutation(median xs lo hi)xs.
Proof. unfold median;repeat(eapply perm_trans;[apply swapIf_perm|]);reflexivity. Qed.
Theorem scan_perm fuel:forall xs pivot i k hi,Permutation(snd(scan fuel xs pivot i k hi))xs.
Proof.
 induction fuel;intros xs pivot i k hi;[apply S.permutation|].
 cbn[scan];destruct(nth k xs 0<?pivot);[eapply perm_trans;[apply IHfuel|apply S.permutation]|apply IHfuel].
Qed.
Theorem scan_bounds fuel:forall xs pivot i k hi,
 i<=fst(scan fuel xs pivot i k hi) /\ fst(scan fuel xs pivot i k hi)<=i+fuel.
Proof.
 induction fuel;intros xs pivot i k hi;[cbn[scan fst];lia|].
 cbn[scan];destruct(nth k xs 0<?pivot).
 - destruct(IHfuel(S.swap nat xs i k)pivot(S i)(S k)hi);lia.
 - destruct(IHfuel xs pivot i(S k)hi);lia.
Qed.
Theorem partition_perm xs lo hi:Permutation(snd(partition xs lo hi))xs.
Proof. unfold partition;eapply perm_trans;[apply scan_perm|apply median_perm]. Qed.
Theorem partition_bounds xs lo hi:lo<=hi->lo<=fst(partition xs lo hi) /\ fst(partition xs lo hi)<=hi.
Proof. intro Bound;unfold partition;pose proof(scan_bounds(hi-lo)(median xs lo hi)(nth hi(median xs lo hi)0)lo lo hi);lia. Qed.
Theorem sort_perm fuel:forall xs lo hi,Permutation(sort fuel xs lo hi)xs.
Proof.
 induction fuel;intros xs lo hi;[reflexivity|].
 cbn[sort];destruct(lo<?hi);[|reflexivity].
 pose proof(partition_perm xs lo hi)as Partition;destruct(partition xs lo hi)as[mid ys];cbn[snd]in Partition.
 destruct(hi<=?mid);[exact Partition|].
 eapply perm_trans;[apply IHfuel|];eapply perm_trans;[apply IHfuel|exact Partition].
Qed.
Theorem run_perm xs lo hi:Permutation(run xs lo hi)xs.
Proof. destruct xs;[reflexivity|apply sort_perm]. Qed.
End SourceDependencyQSort.
Print Assumptions SourceDependencyQSort.run_perm.
