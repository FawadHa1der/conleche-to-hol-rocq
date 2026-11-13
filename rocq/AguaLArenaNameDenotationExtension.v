(** Exact old name interpretations survive the proved table append frames. *)
From ConLeche Require Import X64Words AguaLArenaNameGraph AguaLArenaNameDenotation
  AguaLArenaNameGraphExtension AguaLArenaNameGraphAppend.
Import X64Words AguaLArenaNameGraph AguaLArenaNameDenotation AguaLArenaNameGraphExtension AguaLArenaNameGraphAppend.
Unset Implicit Arguments.
Module AguaLArenaNameDenotationExtension.
Theorem name_denotes_extend before after h n : NameViewsExtend before after ->
  NameDenotes before h n -> NameDenotes after h n.
Proof.
  intros Ext D; induction D.
  - apply denotes_anon,Ext,H.
  - eapply denotes_str; [apply Ext,H|exact IHD].
  - eapply denotes_num; [apply Ext,H|exact IHD].
Qed.
Theorem name_denotes_append graph scratch node dd handle h n :
  NameDenotes graph h n -> NameDenotes (appendNameGraph graph scratch node dd handle) h n.
Proof.
  apply name_denotes_extend,name_graph_views_extend,append_name_graph_extend.
Qed.
Print Assumptions name_denotes_append.
End AguaLArenaNameDenotationExtension.
