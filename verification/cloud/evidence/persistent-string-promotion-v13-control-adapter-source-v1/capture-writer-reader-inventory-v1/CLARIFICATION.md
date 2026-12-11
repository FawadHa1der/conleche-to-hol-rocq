# Summary phase-mode clarification

The retained INVENTORY.md last table row compresses two different validation
steps. The exact reviewed integration performs them separately:

1. compare_prepared (and boundary replay_preparation) uses
   compare_preparation_summaries to validate both the original and expanded
   preparations in prepare-only mode against their separate authenticated
   per-path censuses, then compares the required logical witnesses.
2. After real materialize on the same prepared context,
   validate_materialized_summary validates the nested
   materialized.checked_boundary historical summary in prepare+validate mode
   against the full writer physical map.

The original expanded preparation is not claimed to have already completed the
materializer.validate phase. This clarification changes no source, selection,
physical dependency or authority conclusion. The original fragment is retained
unchanged. No runtime operation or acceptance was performed.
