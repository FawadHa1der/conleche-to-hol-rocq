(** Actual pushed environment contents. At an empty worker environment,
    reversing the returned lists recovers exactly the committed delta. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIndex SourceIndexDelta SourceWorkerView.
Import ListNotations SourceIndexDelta.
Unset Implicit Arguments.
Module SourceDeltaEffects.
Theorem all_consts L:forall fe,env_consts(SourceIndex.environment(pushAll L fe))=rev L++env_consts(SourceIndex.environment fe).
Proof.
 induction L as[|ci L IH];intro fe;[reflexivity|].
 cbn[pushAll rev];rewrite IH;cbn[SourceIndex.push SourceIndex.environment env_consts];rewrite<-app_assoc;reflexivity.
Qed.
Theorem all_tables L:forall fe,env_tables(SourceIndex.environment(pushAll L fe))=env_tables(SourceIndex.environment fe).
Proof. induction L;intro fe;[reflexivity|cbn[pushAll];rewrite IHL;reflexivity]. Qed.
Theorem tables_consts Q:forall fe,env_consts(SourceIndex.environment(SourceIndex.pushTables Q fe))=env_consts(SourceIndex.environment fe).
Proof. induction Q;intro fe;[reflexivity|cbn[SourceIndex.pushTables];rewrite IHQ;reflexivity]. Qed.
Theorem tables_tables Q:forall fe,env_tables(SourceIndex.environment(SourceIndex.pushTables Q fe))=rev Q++env_tables(SourceIndex.environment fe).
Proof.
 induction Q as[|t Q IH];intro fe;[reflexivity|].
 cbn[SourceIndex.pushTables rev];rewrite IH;cbn[SourceIndex.pushTable SourceIndex.environment env_tables];rewrite<-app_assoc;reflexivity.
Qed.
Theorem delta L Q fe:SourceIndex.environment(pushDelta L Q fe)=
 mkEnv(rev L++env_consts(SourceIndex.environment fe))(rev Q++env_tables(SourceIndex.environment fe)).
Proof.
 assert(C:env_consts(SourceIndex.environment(pushDelta L Q fe))=rev L++env_consts(SourceIndex.environment fe))by(unfold pushDelta;rewrite tables_consts,all_consts;reflexivity).
 assert(T:env_tables(SourceIndex.environment(pushDelta L Q fe))=rev Q++env_tables(SourceIndex.environment fe))by(unfold pushDelta;rewrite tables_tables,all_tables;reflexivity).
 destruct(SourceIndex.environment(pushDelta L Q fe));cbn in C,T;subst;reflexivity.
Qed.
Theorem worker hash B slots v L Q:
 rev(env_consts(SourceIndex.environment(pushDelta L Q(SourceWorkerView.make hash B slots v))))=L/\
 rev(env_tables(SourceIndex.environment(pushDelta L Q(SourceWorkerView.make hash B slots v))))=Q.
Proof. rewrite delta;cbn[SourceWorkerView.make SourceIndex.environment env_consts env_tables];rewrite !app_nil_r,!rev_involutive;split;reflexivity. Qed.
End SourceDeltaEffects.
Print Assumptions SourceDeltaEffects.worker.
