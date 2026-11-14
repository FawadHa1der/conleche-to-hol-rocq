(** Skeletons of concrete index pushes, at arbitrary worker views. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIndex SourceIndexDelta SourceInstallSkel.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSkelPush.
Import SourceInstallSkel.
Definition skels fe:=envSkels(SourceIndex.environment fe).
Theorem push fe ci:skels(SourceIndex.push fe ci)=ciSkel ci::skels fe.
Proof. reflexivity. Qed.
Theorem table fe t:skels(SourceIndex.pushTable fe t)=skels fe.
Proof. reflexivity. Qed.
Theorem many cs:forall fe,skels(SourceIndexDelta.pushAll cs fe)=fold_left(fun acc ci=>ciSkel ci::acc)cs(skels fe).
Proof. induction cs;intro fe;[reflexivity|cbn[SourceIndexDelta.pushAll fold_left];rewrite IHcs,push;reflexivity]. Qed.
Theorem tables ts:forall fe,skels(SourceIndex.pushTables ts fe)=skels fe.
Proof. induction ts;intro fe;[reflexivity|cbn[SourceIndex.pushTables];rewrite IHts;reflexivity]. Qed.
Lemma fold_cons A D(f:A->D)xs:forall ys,fold_left(fun acc x=>f x::acc)xs ys=rev(map f xs)++ys.
Proof. induction xs;intro ys;[reflexivity|cbn[fold_left map rev];rewrite IHxs,<-app_assoc;reflexivity]. Qed.
End SourceSkelPush.
Print Assumptions SourceSkelPush.many.
