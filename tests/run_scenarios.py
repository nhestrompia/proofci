"""Run the scenarios in parallel, optionally one shard of them.

    python3 -m tests.run_scenarios --shard 2/5 --jobs 4 [--output DIR] [--arch amd64] [--weights FILE] [NAME ...]
"""

from tests.test_scenarios import main

raise SystemExit(main())
