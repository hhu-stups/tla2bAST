package de.tla2b;

import java.io.File;
import java.io.IOException;

import de.tla2b.exceptions.NotImplementedException;
import de.tla2b.exceptions.TLA2BException;
import de.tla2b.exceptions.TLA2BFrontEndException;
import de.tla2b.global.TranslationGlobals;
import de.tla2b.util.DebugUtils;
import de.tla2bAst.Translator;

import org.apache.commons.cli.CommandLine;
import org.apache.commons.cli.DefaultParser;
import org.apache.commons.cli.Option;
import org.apache.commons.cli.Options;
import org.apache.commons.cli.ParseException;
import org.apache.commons.cli.help.HelpFormatter;

public class TLA2B {
	public static final String VERSION = "version";
	public static final String VERBOSE = "verbose";
	public static final String CONFIG = "config";

	private String mainFile;
	private String configFile;

	private static void printHelp(Options options) throws IOException {
		HelpFormatter.builder()
			.setShowSince(false)
			.get()
			.printHelp("java -jar TLA2B.jar [file]", "", options, "", true);
	}

	public void handleParameter(String[] args) throws IOException {
		DefaultParser parser = new DefaultParser();
		Options options = getCommandlineOptions();
		try {
			CommandLine line = parser.parse(options, args);
			String[] remainingArgs = line.getArgs();
			DebugUtils.setDebugMode(line.hasOption(VERBOSE));
			if (line.hasOption(VERSION)) {
				System.out.println("TLA2B version: " + TranslationGlobals.VERSION_NUMBER);
				if (remainingArgs.length == 0) {
					System.exit(0);
				}
			}
			if (line.hasOption(CONFIG)) {
				configFile = line.getOptionValue(CONFIG);
			}
			if (remainingArgs.length != 1) {
				System.out.println("Error: expected a module file.");
				printHelp(options);
				System.exit(-1);
			} else {
				mainFile = remainingArgs[0];
			}
		} catch (ParseException e) {
			System.out.println(e.getMessage());
			printHelp(options);
			System.exit(-1);
		}

	}

	public static void main(String[] args) throws IOException {
		// To indicate an error we use the exit code -1
		TLA2B tla2b = new TLA2B();
		tla2b.handleParameter(args);

		Translator translator;
		try {
			translator = new Translator(new File(tla2b.mainFile), tla2b.configFile == null ? null : new File(tla2b.configFile));
			translator.translate();
		} catch (TLA2BFrontEndException e) {
			System.err.print("**** Parse Error ****\n");
			System.err.println(e.getMessage());
			System.exit(-1);
			return;
		} catch (NotImplementedException e) {
			System.err.print("**** Translation Error ****\n");
			System.err.print("Not implemented:\n");
			System.err.println(e.getMessage());
			System.exit(-1);
			return;
		} catch (TLA2BException | RuntimeException e) {
			System.err.print("**** Translation Error ****\n");
			System.err.println(e.getMessage());
			DebugUtils.printStackTrace(e);
			System.exit(-1);
			return;
		}
		translator.createMachineFile();
		translator.createProbFile();
	}

	private static Options getCommandlineOptions() {
		Options options = new Options();
		options.addOption(VERSION, false, "prints the current version of TLA2B");
		options.addOption(VERBOSE, false, "makes output more verbose");

		Option config = Option.builder(CONFIG)
			.argName("file")
			.hasArg()
			.desc("config file")
			.get();
		options.addOption(config);
		return options;
	}
}
