#!/usr/bin/env python3
"""Import a flattened runner root tar with the source image's runtime config."""

import argparse
import json
import subprocess
import sys


def inspect_config(image):
    raw = subprocess.run(["docker", "inspect", image], check=True, text=True,
                         capture_output=True).stdout
    return json.loads(raw)[0]["Config"]


def import_runner(source, tar_path, target):
    config = inspect_config(source)
    command = ["docker", "import"]
    for value in config.get("Env") or []:
        command += ["--change", f"ENV {value}"]
    if config.get("WorkingDir"):
        command += ["--change", f"WORKDIR {config['WorkingDir']}"]
    if config.get("User"):
        command += ["--change", f"USER {config['User']}"]
    if config.get("Entrypoint"):
        command += ["--change", "ENTRYPOINT " + json.dumps(config["Entrypoint"])]
    if config.get("Cmd"):
        command += ["--change", "CMD " + json.dumps(config["Cmd"])]
    command += [tar_path, target]
    subprocess.run(command, check=True)


def main(argv=None):
    parser = argparse.ArgumentParser()
    parser.add_argument("--source", required=True)
    parser.add_argument("--tar", required=True)
    parser.add_argument("--target", required=True)
    args = parser.parse_args(argv)
    try:
        import_runner(args.source, args.tar, args.target)
    except (subprocess.CalledProcessError, KeyError, IndexError, json.JSONDecodeError) as error:
        print(f"import_runner: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
