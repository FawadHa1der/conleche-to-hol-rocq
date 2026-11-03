(** Generated verbatim from the first line of upstream's accepted fixture
    tests/e2e/ind_empty_idx.ndjson. See revisions.json for hashes. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax Frontend MainTheorem.
Import ListNotations.
Definition upstreamHeader : list nat := [123;34;109;101;116;97;34;58;123;34;101;120;112;111;114;116;101;114;34;58;123;34;110;97;109;101;34;58;34;108;101;97;110;52;101;120;112;111;114;116;34;44;34;118;101;114;115;105;111;110;34;58;34;51;46;49;46;48;34;125;44;34;102;111;114;109;97;116;34;58;123;34;118;101;114;115;105;111;110;34;58;34;51;46;49;46;48;34;125;44;34;108;101;97;110;34;58;123;34;103;105;116;104;97;115;104;34;58;34;102;55;50;99;51;53;98;51;102;54;51;55;99;56;99;54;53;55;49;100;51;53;51;55;52;50;49;54;56;97;98;54;54;99;99;50;50;99;48;48;34;44;34;118;101;114;115;105;111;110;34;58;34;52;46;50;57;46;49;34;125;125;125].
Example audit_upstream_header_rejected :
  scanLine upstreamHeader = inl ErrParseError.
Proof. vm_compute. reflexivity. Qed.
Example audit_upstream_header_pipeline_rejected :
  runPipeline [upstreamHeader ++ [10]] = inl ErrParseError.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions audit_upstream_header_pipeline_rejected.

(** Hence the complete upstream fixture is rejected regardless of its body. *)
Theorem audit_every_file_with_upstream_header_rejected : forall tail,
  runPipeline [upstreamHeader ++ 10 :: tail] = inl ErrParseError.
Proof.
  intro tail.
  unfold runPipeline, builtinPreludeE, parseChunks.
  cbn [concatBytes]. rewrite app_nil_r.
  rewrite splitLines_line by (vm_compute; reflexivity).
  cbn [parseLines]. rewrite audit_upstream_header_rejected.
  reflexivity.
Qed.
Print Assumptions audit_every_file_with_upstream_header_rejected.
